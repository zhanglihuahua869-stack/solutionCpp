// Solver v3 CF2291: path-cover guided construction, memetic pool,
// candidate local search, random segment DP. argv1=time, argv2=ablation mask.
#include <bits/stdc++.h>
using namespace std;
static int N;
static long long L0v, Bv;
static vector<int> Qm, Ov, Pin, Pout, Lwin, Rwin;
static vector<int> Lorig, Rorig;
static vector<vector<int>> TopIn, TopOut;
static vector<int> TopoOrder;
static vector<int> Smat, Rmat;
static vector<vector<int>> Preds, Succs;
static vector<pair<int,int>> Edges;
static vector<char> DirectMat;
static long long Qsum_m = 0;
static vector<unsigned long long> DescBits, AncBits;
static int Words = 0;
static vector<int> Crit;
static vector<double> OutVal;
static double AlphaEst = 1e-4;
static vector<int> GuideSucc, GuidePos;
static int Abl = 0;
static double TightScore = 0;
static double FastAlpha = 0;
static double InvB = 0.0;
static mt19937 Rng;
static chrono::steady_clock::time_point TStart;
static double TimeLimitSec = 4.5;
static double SoftDeadlineSec = 4.35;
static inline double elapsed() {
  return chrono::duration<double>(chrono::steady_clock::now() - TStart).count();
}
static inline double urand() {
  return (Rng() >> 8) * (1.0 / 16777216.0);
}
static inline int randint(int lo, int hi) {
  if (Abl & 2097152)
    return lo + (int)(((unsigned long long)(Rng() >> 8) * (unsigned int)(hi - lo + 1)) >> 24);
  return lo + (int)(Rng() % (unsigned int)(hi - lo + 1));
}
static inline bool bitTest(const vector<unsigned long long>& bits, int a, int b) {
  return (bits[(size_t)a * Words + (b >> 6)] >> (b & 63)) & 1ULL;
}
struct State {
  vector<int> pi;
  vector<int> pos;
  long long Gm = 0, Em = 0, Cost = 0;
};
static void evaluate(State& st) {
  st.pos.assign(N, 0);
  for (int k = 1; k <= N; ++k) st.pos[st.pi[k]] = k;
  st.Gm = 0; st.Em = 0;
  for (int k = 1; k < N; ++k) {
    int a = st.pi[k], b = st.pi[k + 1];
    st.Gm += Smat[a * N + b];
    st.Em += Rmat[a * N + b];
  }
  long long T = L0v, cost = 0;
  for (int k = 1; k <= N; ++k) {
    int a = st.pi[k];
    cost += (long long)Pin[a] * T + (long long)Pout[a] * Ov[a];
    T += Ov[a];
  }
  st.Cost = cost;
}
static State makeState(const vector<int>& order0) {
  State st;
  st.pi.assign(N + 1, -1);
  for (int k = 0; k < N; ++k) st.pi[k + 1] = order0[k];
  evaluate(st);
  return st;
}
static bool precWinFeasible(const State& st) {
  const vector<int>& LW = Lorig.empty() ? Lwin : Lorig;
  const vector<int>& RW = Rorig.empty() ? Rwin : Rorig;
  vector<char> seen(N, 0);
  for (int k = 1; k <= N; ++k) {
    int a = st.pi[k];
    if (a < 0 || a >= N || seen[a]) return false;
    seen[a] = 1;
    if (k < LW[a] || k > RW[a]) return false;
    if (st.pos[a] != k) return false;
  }
  for (auto& e : Edges) if (st.pos[e.first] >= st.pos[e.second]) return false;
  return true;
}
static inline double logTerm(long long Gm) {
  long long base = Qsum_m + Gm;
  if (base <= 0) return log(0.001);
  return log(base / 1000.0);
}
static double exactF(const State& st, double pbud) {
  double f = logTerm(st.Gm) - (double)st.Cost * InvB - 2e-6 * (double)st.Em;
  if (st.Cost > Bv) f -= pbud * (double)(st.Cost - Bv) * InvB;
  return f;
}
static inline double logDelta(long long dGm, long long Gm) {
  if (dGm == 0) return 0.0;
  long long base = Qsum_m + Gm;
  if (base <= 0) {
    if (dGm <= 0) return 0.0;
    return log((double)dGm);
  }
  if (base + dGm <= 0) return -log((double)base);
  double x = (double)dGm / (double)base;
  if (x > -0.05 && x < 0.05) return x - x * x * 0.5 + x * x * x / 3.0;
  return log1p(x);
}
static bool HaveBestFeas = false;
static State BestFeas;
static double BestFeasF = -1e100;
static bool HaveBestPW = false;
static State BestPW;
static long long BestPWCost = (long long)4e18;
static void updateBest(const State& st) {
  bool wantPW = st.Cost < BestPWCost;
  double f = 0.0;
  bool wantFeas = false;
  if (st.Cost <= Bv) {
    f = exactF(st, 0.0);
    wantFeas = !HaveBestFeas || f > BestFeasF;
  }
  if (!wantPW && !wantFeas) return;
  if (!precWinFeasible(st)) return;
  if (wantPW) {
    BestPWCost = st.Cost; BestPW = st; HaveBestPW = true;
  }
  if (wantFeas) {
    BestFeasF = f; BestFeas = st; HaveBestFeas = true;
  }
}
struct Delta { long long dGm = 0, dEm = 0, dCost = 0; };
static inline void addEdge(int u, int v, int sign, Delta& d) {
  if (u >= 0 && v >= 0) {
    d.dGm += (long long)sign * Smat[u * N + v];
    d.dEm += (long long)sign * Rmat[u * N + v];
  }
}
static inline double deltaF(const Delta& d, const State& st, double pbud) {
  double f = ((Abl & 2097152) && FastAlpha > 0
      ? FastAlpha * (double)d.dGm : logDelta(d.dGm, st.Gm))
    - (double)d.dCost * InvB - 2e-6 * (double)d.dEm;
  long long nc = st.Cost + d.dCost;
  double pen = 0.0;
  if (nc > Bv) pen += (double)(nc - Bv);
  if (st.Cost > Bv) pen -= (double)(st.Cost - Bv);
  f -= pbud * pen * InvB;
  return f;
}
static inline void relocateAdj(const State& st, int i, int j, Delta& d) {
  int x = st.pi[i];
  int a = i > 1 ? st.pi[i - 1] : -1;
  int b = i < N ? st.pi[i + 1] : -1;
  addEdge(a, x, -1, d); addEdge(x, b, -1, d); addEdge(a, b, +1, d);
  if (j > i) {
    int left = st.pi[j];
    int right = j < N ? st.pi[j + 1] : -1;
    addEdge(left, right, -1, d); addEdge(left, x, +1, d); addEdge(x, right, +1, d);
  } else {
    int left = j > 1 ? st.pi[j - 1] : -1;
    int right = st.pi[j];
    addEdge(left, right, -1, d); addEdge(left, x, +1, d); addEdge(x, right, +1, d);
  }
}
static inline void swapAdj(const State& st, int i, int j, Delta& d) {
  int ks[4] = {i - 1, i, j - 1, j};
  for (int t = 0; t < 4; ++t) {
    int k = ks[t];
    if (k < 1 || k >= N) continue;
    bool dup = false;
    for (int s = 0; s < t; ++s) if (ks[s] == k) dup = true;
    if (dup) continue;
    int u0 = st.pi[k], v0 = st.pi[k + 1];
    int u1 = (k == i ? st.pi[j] : (k == j ? st.pi[i] : u0));
    int v1 = (k + 1 == i ? st.pi[j] : (k + 1 == j ? st.pi[i] : v0));
    addEdge(u0, v0, -1, d); addEdge(u1, v1, +1, d);
  }
}
static inline void oroptAdj(const State& st, int i, int L, int s, Delta& d) {
  int first = st.pi[i], last = st.pi[i + L - 1];
  int a = i > 1 ? st.pi[i - 1] : -1;
  int b = i + L <= N ? st.pi[i + L] : -1;
  addEdge(a, first, -1, d); addEdge(last, b, -1, d); addEdge(a, b, +1, d);
  if (s > i) {
    int left = st.pi[s + L - 1];
    int right = s + L <= N ? st.pi[s + L] : -1;
    addEdge(left, right, -1, d); addEdge(left, first, +1, d); addEdge(last, right, +1, d);
  } else {
    int left = s > 1 ? st.pi[s - 1] : -1;
    int right = st.pi[s];
    addEdge(left, right, -1, d); addEdge(left, first, +1, d); addEdge(last, right, +1, d);
  }
}
static bool relocateSA(const State& st, int i, int j, Delta& d) {
  if (i == j) return false;
  int x = st.pi[i];
  if (j < Lwin[x] || j > Rwin[x]) return false;
  d = Delta();
  if (j > i) {
    for (int k = i + 1; k <= j; ++k) {
      int y = st.pi[k];
      if (k - 1 < Lwin[y]) return false;
      if (bitTest(DescBits, x, y)) return false;
      d.dCost += (long long)Pin[x] * Ov[y] - (long long)Ov[x] * Pin[y];
    }
  } else {
    for (int k = j; k < i; ++k) {
      int y = st.pi[k];
      if (k + 1 > Rwin[y]) return false;
      if (bitTest(AncBits, x, y)) return false;
      d.dCost += (long long)Ov[x] * Pin[y] - (long long)Pin[x] * Ov[y];
    }
  }
  relocateAdj(st, i, j, d);
  return true;
}
static bool swapSA(const State& st, int i, int j, Delta& d) {
  if (i == j) return false;
  if (i > j) swap(i, j);
  int x = st.pi[i], y = st.pi[j];
  if (j < Lwin[x] || j > Rwin[x] || i < Lwin[y] || i > Rwin[y]) return false;
  if (bitTest(DescBits, x, y)) return false;
  long long sumO = 0, sumP = 0;
  for (int k = i + 1; k < j; ++k) {
    int z = st.pi[k];
    if (bitTest(DescBits, x, z)) return false;
    if (bitTest(AncBits, y, z)) return false;
    sumO += Ov[z]; sumP += Pin[z];
  }
  d = Delta();
  d.dCost = (long long)(Pin[x] - Pin[y]) * sumO + (long long)(Ov[y] - Ov[x]) * sumP
      + (long long)Ov[y] * Pin[x] - (long long)Ov[x] * Pin[y];
  swapAdj(st, i, j, d);
  return true;
}
static bool oroptSA(const State& st, int i, int L, int s, Delta& d) {
  if (s == i || i + L - 1 > N || s + L - 1 > N || s < 1) return false;
  for (int t = 0; t < L; ++t) {
    int node = st.pi[i + t];
    if (s + t < Lwin[node] || s + t > Rwin[node]) return false;
  }
  long long sumOcross = 0, sumPcross = 0, sumOblock = 0, sumPblock = 0;
  for (int t = 0; t < L; ++t) { int node = st.pi[i + t]; sumOblock += Ov[node]; sumPblock += Pin[node]; }
  if (s > i) {
    for (int k = i + L; k <= s + L - 1; ++k) {
      int z = st.pi[k];
      if (k - L < Lwin[z]) return false;
      for (int t = 0; t < L; ++t) if (bitTest(DescBits, st.pi[i + t], z)) return false;
      sumOcross += Ov[z]; sumPcross += Pin[z];
    }
    d = Delta();
    d.dCost = sumOcross * sumPblock - sumOblock * sumPcross;
  } else {
    for (int k = s; k < i; ++k) {
      int z = st.pi[k];
      if (k + L > Rwin[z]) return false;
      for (int t = 0; t < L; ++t) if (bitTest(AncBits, st.pi[i + t], z)) return false;
      sumOcross += Ov[z]; sumPcross += Pin[z];
    }
    d = Delta();
    d.dCost = sumOblock * sumPcross - sumOcross * sumPblock;
  }
  oroptAdj(st, i, L, s, d);
  return true;
}
static bool reversalSA(const State& st, int i, int j, Delta& d) {
  if (j <= i) return false;
  for (int k = i; k <= j; ++k) {
    int node = st.pi[k];
    int np = i + j - k;
    if (np < Lwin[node] || np > Rwin[node]) return false;
    for (int u : Preds[node]) if (st.pos[u] >= i && st.pos[u] <= j) return false;
  }
  d = Delta();
  for (int k = i; k < j; ++k) {
    int a = st.pi[k], b = st.pi[k + 1];
    d.dGm += (long long)Smat[b * N + a] - Smat[a * N + b];
    d.dEm += (long long)Rmat[b * N + a] - Rmat[a * N + b];
  }
  int left = i > 1 ? st.pi[i - 1] : -1;
  int right = j < N ? st.pi[j + 1] : -1;
  addEdge(left, st.pi[i], -1, d); addEdge(left, st.pi[j], +1, d);
  addEdge(st.pi[j], right, -1, d); addEdge(st.pi[i], right, +1, d);
  long long sumO = 0, sumP = 0, sumOP = 0, cseg = 0, prefO = 0;
  for (int k = i; k <= j; ++k) {
    int node = st.pi[k];
    cseg += (long long)Pin[node] * prefO;
    prefO += Ov[node];
    sumO += Ov[node]; sumP += Pin[node]; sumOP += (long long)Ov[node] * Pin[node];
  }
  long long reversed = sumO * sumP - sumOP - cseg;
  d.dCost = reversed - cseg;
  return true;
}
struct Move { int type = -1; int i = 0, j = 0, L = 1; double dF = -1e100; Delta d; };
static void applyMovePi(vector<int>& pi, const Move& m) {
  if (m.type == 0) {
    if (m.j > m.i) rotate(pi.begin() + m.i, pi.begin() + m.i + 1, pi.begin() + m.j + 1);
    else rotate(pi.begin() + m.j, pi.begin() + m.i, pi.begin() + m.i + 1);
  } else if (m.type == 1) {
    swap(pi[m.i], pi[m.j]);
  } else if (m.type == 2) {
    if (m.j > m.i) rotate(pi.begin() + m.i, pi.begin() + m.i + m.L, pi.begin() + m.j + m.L);
    else rotate(pi.begin() + m.j, pi.begin() + m.i, pi.begin() + m.i + m.L);
  } else if (m.type == 3) {
    reverse(pi.begin() + m.i, pi.begin() + m.j + 1);
  }
}
static void refreshPosRange(State& st, int lo, int hi) {
  lo = max(lo, 1); hi = min(hi, N);
  for (int k = lo; k <= hi; ++k) st.pos[st.pi[k]] = k;
}
static pair<int,int> hallRestriction(const vector<char>& placed, int pos) {
  static vector<int> freqR, freqL;
  freqR.assign(N + 2, 0); freqL.assign(N + 2, 0);
  for (int i = 0; i < N; ++i) if (!placed[i]) {
    freqR[Rwin[i]]++;
    freqL[Lwin[i]]++;
  }
  int rLimit = N, lLimit = N + 1;
  int cnt = 0;
  for (int t = pos; t <= N; ++t) {
    cnt += freqR[t];
    if (cnt == t - pos + 1) { rLimit = t; break; }
  }
  cnt = 0;
  for (int t = N; t > pos; --t) {
    cnt += freqL[t];
    if (cnt == N - t + 1) lLimit = t;
  }
  return {rLimit, lLimit};
}
struct ConstructParams {
  double gW = 1, costW = 1, outW = 0.3, urgW = 0.5, critW = 0.2, noise = 0.1;
  int topK = 5;
  double linkW = 0, posW = 0;
};
static bool constructGreedy(const ConstructParams& prm, State& out) {
  vector<int> indeg(N), order;
  order.reserve(N);
  for (int i = 0; i < N; ++i) indeg[i] = (int)Preds[i].size();
  vector<char> placed(N, 0);
  long long pinRem = 0;
  for (int i = 0; i < N; ++i) pinRem += Pin[i];
  double adjScale = AlphaEst * 50.0 + 0.001;
  double costCoeff = prm.costW * InvB;
  int prev = -1;
  vector<pair<double,int>> cand;
  cand.reserve(N);
  for (int pos = 1; pos <= N; ++pos) {
    int urgent = -1, urgentCnt = 0;
    for (int i = 0; i < N; ++i) if (!placed[i] && Rwin[i] == pos) { urgent = i; ++urgentCnt; }
    if (urgentCnt > 1) return false;
    pair<int,int> hall = hallRestriction(placed, pos);
    cand.clear();
    for (int i = 0; i < N; ++i) {
      if (placed[i] || indeg[i] > 0) continue;
      if (pos < Lwin[i] || pos > Rwin[i]) continue;
      if (Rwin[i] > hall.first || Lwin[i] >= hall.second) continue;
      double score = 0.0;
      if (prev >= 0)
        score += prm.gW * (AlphaEst * Smat[prev * N + i] / 1000.0
                 - 0.002 * Rmat[prev * N + i] / 1000.0);
      score += prm.outW * OutVal[i];
      score -= costCoeff * (double)Ov[i] * (double)(pinRem - Pin[i]);
      int slack = Rwin[i] - pos;
      score += prm.urgW * adjScale * (1.0 - (double)slack / max(1, N));
      score += prm.critW * adjScale * (double)Crit[i] / max(1, N);
      if (prev >= 0 && prm.linkW > 0 && (int)GuideSucc.size() == N
          && GuideSucc[prev] == i) score += prm.linkW;
      if (prm.posW > 0 && (int)GuidePos.size() == N && GuidePos[i] > 0)
        score -= prm.posW * adjScale * abs(pos - GuidePos[i]) / max(1, N);
      cand.push_back({score, i});
    }
    if (cand.empty()) return false;
    int pick = -1;
    if (urgentCnt == 1) {
      bool ok = false;
      for (auto& cd : cand) if (cd.second == urgent) ok = true;
      if (!ok) return false;
      pick = urgent;
    } else {
      int K = min<int>(prm.topK, (int)cand.size());
      partial_sort(cand.begin(), cand.begin() + K, cand.end(),
            [](const pair<double,int>& a, const pair<double,int>& b){ return a.first > b.first; });
      if (K == 1 || prm.noise <= 0) {
        pick = cand[0].second;
      } else {
        double mx = cand[0].first;
        double tau = prm.noise * (mx - cand[K - 1].first + adjScale) + 1e-18;
        double sum = 0;
        double w[16];
        for (int t = 0; t < K; ++t) { w[t] = exp((cand[t].first - mx) / tau); sum += w[t]; }
        double r = urand() * sum;
        pick = cand[K - 1].second;
        for (int t = 0; t < K; ++t) { r -= w[t]; if (r <= 0) { pick = cand[t].second; break; } }
      }
    }
    placed[pick] = 1;
    order.push_back(pick);
    pinRem -= Pin[pick];
    prev = pick;
    for (int v : Succs[pick]) --indeg[v];
  }
  out = makeState(order);
  return true;
}
static bool constructByKey(int mode, double noiseFrac, State& out) {
  vector<double> key(N);
  for (int i = 0; i < N; ++i) {
    if (mode == 0) key[i] = log((Ov[i] + 1.0) / Pin[i]);
    else if (mode == 1) key[i] = -log((double)Pin[i]);
    else if (mode == 2) key[i] = log(Ov[i] + 1.0);
    else if (mode == 3) key[i] = log((Ov[i] + 1.0) / Pin[i]) + 2.0 * Rwin[i] / max(1, N);
    else key[i] = Rwin[i] / (double)max(1, N) + 0.1 * log((Ov[i] + 1.0) / Pin[i]);
  }
  double mn = *min_element(key.begin(), key.end());
  double mx = *max_element(key.begin(), key.end());
  double noiseScale = noiseFrac * max(1e-9, mx - mn);
  vector<int> indeg(N), order;
  order.reserve(N);
  for (int i = 0; i < N; ++i) indeg[i] = (int)Preds[i].size();
  vector<char> placed(N, 0);
  for (int pos = 1; pos <= N; ++pos) {
    int urgent = -1, urgentCnt = 0;
    for (int i = 0; i < N; ++i) if (!placed[i] && Rwin[i] == pos) { urgent = i; ++urgentCnt; }
    if (urgentCnt > 1) return false;
    pair<int,int> hall = hallRestriction(placed, pos);
    int pick = -1;
    double bestKey = 1e100;
    for (int i = 0; i < N; ++i) {
      if (placed[i] || indeg[i] > 0) continue;
      if (pos < Lwin[i] || pos > Rwin[i]) continue;
      if (Rwin[i] > hall.first || Lwin[i] >= hall.second) continue;
      if (urgentCnt == 1 && i != urgent) continue;
      double k = key[i] + (noiseScale > 0 ? noiseScale * urand() : 0.0);
      if (k < bestKey) { bestKey = k; pick = i; }
    }
    if (pick < 0) return false;
    placed[pick] = 1;
    order.push_back(pick);
    for (int v : Succs[pick]) --indeg[v];
  }
  out = makeState(order);
  return true;
}
static vector<int> topoOrder(int mode) {
  vector<int> indeg(N);
  for (int i = 0; i < N; ++i) indeg[i] = (int)Preds[i].size();
  vector<double> key(N);
  for (int i = 0; i < N; ++i) {
    if (mode == 0) key[i] = Rwin[i];
    else if (mode == 1) key[i] = (double)Ov[i] / Pin[i];
    else if (mode == 2) key[i] = Lwin[i];
    else key[i] = urand();
  }
  vector<int> order;
  vector<char> done(N, 0);
  for (int t = 0; t < N; ++t) {
    int pick = -1;
    for (int i = 0; i < N; ++i)
      if (!done[i] && indeg[i] == 0 && (pick < 0 || key[i] < key[pick])) pick = i;
    if (pick < 0) break;
    done[pick] = 1; order.push_back(pick);
    for (int v : Succs[pick]) --indeg[v];
  }
  for (int i = 0; i < N; ++i) if (!done[i]) order.push_back(i);
  return order;
}
static bool constructDFS(const ConstructParams& prm, double deadline,
            int maxBranch, State& out) {
  vector<int> indeg(N), order;
  order.reserve(N);
  for (int i = 0; i < N; ++i) indeg[i] = (int)Preds[i].size();
  vector<char> placed(N, 0);
  vector<int> est(N), lst(N);
  long long pinRem = 0;
  for (int i = 0; i < N; ++i) pinRem += Pin[i];
  double adjScale = AlphaEst * 50.0 + 0.001;
  long long nodes = 0;
  bool aborted = false;
  function<bool(int)> forwardOk = [&](int nextPos) -> bool {
    if (nextPos > N) return true;
    for (int idx = 0; idx < N; ++idx) {
      int i = TopoOrder[idx];
      if (placed[i]) continue;
      int e = max(Lwin[i], nextPos);
      for (int u : Preds[i]) if (!placed[u]) e = max(e, est[u] + 1);
      est[i] = e;
      if (e > Rwin[i]) return false;
    }
    for (int idx = N - 1; idx >= 0; --idx) {
      int i = TopoOrder[idx];
      if (placed[i]) continue;
      int l = Rwin[i];
      for (int v : Succs[i]) if (!placed[v]) l = min(l, lst[v] - 1);
      lst[i] = l;
      if (l < est[i]) return false;
    }
    static vector<int> freq;
    freq.assign(N + 2, 0);
    for (int i = 0; i < N; ++i) if (!placed[i]) freq[Rwin[i]]++;
    int cnt = 0;
    for (int t = nextPos; t <= N; ++t) {
      cnt += freq[t];
      if (cnt > t - nextPos + 1) return false;
    }
    freq.assign(N + 2, 0);
    for (int i = 0; i < N; ++i) if (!placed[i]) freq[Lwin[i]]++;
    cnt = 0;
    for (int t = N; t >= nextPos; --t) {
      cnt += freq[t];
      if (cnt > N - t + 1) return false;
    }
    return true;
  };
  function<bool(int,int)> dfs = [&](int pos, int prev) -> bool {
    if (pos > N) return true;
    if ((++nodes & 255) == 0 && elapsed() > deadline) { aborted = true; return false; }
    pair<int,int> hall = hallRestriction(placed, pos);
    vector<pair<double,int>> cand;
    for (int i = 0; i < N; ++i) {
      if (placed[i] || indeg[i] > 0) continue;
      if (pos < Lwin[i] || pos > Rwin[i]) continue;
      if (Rwin[i] > hall.first || Lwin[i] >= hall.second) continue;
      double score = 0.0;
      if (prev >= 0)
        score += prm.gW * (AlphaEst * Smat[prev * N + i] / 1000.0
                 - 0.002 * Rmat[prev * N + i] / 1000.0);
      score += prm.outW * OutVal[i];
      score -= prm.costW * InvB * (double)Ov[i] * (double)(pinRem - Pin[i]);
      int slack = Rwin[i] - pos;
      score += prm.urgW * adjScale * (1.0 - (double)slack / max(1, N));
      score += prm.critW * adjScale * (double)Crit[i] / max(1, N);
      if (prm.noise > 0) score += prm.noise * adjScale * urand();
      if (Rwin[i] == pos) score += 1e9;
      cand.push_back({score, i});
    }
    if (cand.empty()) return false;
    sort(cand.begin(), cand.end(),
      [](const pair<double,int>& a, const pair<double,int>& b){ return a.first > b.first; });
    int tries = min<int>(maxBranch, (int)cand.size());
    for (int t = 0; t < tries; ++t) {
      int pick = cand[t].second;
      placed[pick] = 1;
      order.push_back(pick);
      pinRem -= Pin[pick];
      for (int v : Succs[pick]) --indeg[v];
      if (forwardOk(pos + 1) && dfs(pos + 1, pick)) return true;
      for (int v : Succs[pick]) ++indeg[v];
      pinRem += Pin[pick];
      order.pop_back();
      placed[pick] = 0;
      if (aborted) return false;
    }
    return false;
  };
  if (!forwardOk(1)) return false;
  if (!dfs(1, -1)) return false;
  out = makeState(order);
  return precWinFeasible(out);
}
static bool solveDP(double alpha, double costCoeff, State& out) {
  int M = 1 << N;
  vector<int> predMask(N, 0), popcnt(M, 0), sumO(M, 0);
  for (int i = 0; i < N; ++i) for (int u : Preds[i]) predMask[i] |= 1 << u;
  for (int mask = 1; mask < M; ++mask) {
    int b = __builtin_ctz(mask);
    int pm = mask ^ (1 << b);
    popcnt[mask] = popcnt[pm] + 1;
    sumO[mask] = sumO[pm] + Ov[b];
  }
  vector<double> edgeVal(N * N);
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j)
      edgeVal[i * N + j] = alpha * Smat[i * N + j] / 1000.0 - 0.002 * Rmat[i * N + j] / 1000.0;
  const double NEG = -1e100;
  vector<double> dp((size_t)M * N, NEG);
  vector<signed char> parent((size_t)M * N, -1);
  double costFactor = costCoeff * InvB;
  int elig[20];
  for (int mask = 0; mask < M; ++mask) {
    int pos = popcnt[mask];
    if (pos >= N) continue;
    int ec = 0;
    for (int j = 0; j < N; ++j) {
      if (mask & (1 << j)) continue;
      if ( (predMask[j] & mask) != predMask[j]) continue;
      if (pos + 1 < Lwin[j] || pos + 1 > Rwin[j]) continue;
      elig[ec++] = j;
    }
    if (ec == 0) continue;
    if (mask == 0) {
      for (int t = 0; t < ec; ++t) dp[(size_t)(1 << elig[t]) * N + elig[t]] = 0.0;
      continue;
    }
    double so = sumO[mask];
    for (int last = 0; last < N; ++last) {
      if (!(mask & (1 << last))) continue;
      double cur = dp[(size_t)mask * N + last];
      if (cur == NEG) continue;
      const double* ev = &edgeVal[last * N];
      for (int t = 0; t < ec; ++t) {
        int j = elig[t];
        double val = cur + ev[j] - costFactor * (double)Pin[j] * so;
        size_t idx = (size_t)(mask | (1 << j)) * N + j;
        if (val > dp[idx]) { dp[idx] = val; parent[idx] = (signed char)last; }
      }
    }
  }
  int full = M - 1, bestLast = -1;
  double bestVal = NEG;
  for (int last = 0; last < N; ++last) {
    double v = dp[(size_t)full * N + last];
    if (v > bestVal) { bestVal = v; bestLast = last; }
  }
  if (bestLast < 0 || bestVal == NEG) return false;
  vector<int> order(N);
  int mask = full, cur = bestLast;
  for (int k = N - 1; k >= 0; --k) {
    order[k] = cur;
    int p = parent[(size_t)mask * N + cur];
    mask ^= 1 << cur;
    cur = p;
  }
  out = makeState(order);
  return true;
}
static int sampleDist() {
  double r = urand();
  if (r < 0.5) return randint(1, max(1, min(10, N)));
  if (r < 0.8) return randint(1, max(1, min(50, N)));
  return randint(1, max(1, N));
}
static double tempScale(const State& st) {
  double alpha = 1.0 / max(1.0, (Qsum_m + st.Gm) / 1000.0);
  double sAdj = alpha * 30.0;
  double sCost = min(2.0, (double)st.Cost * InvB) * 0.5 / max(1, N);
  return max(1e-7, 6.0 * (sAdj + sCost + 0.0006));
}
static void anneal(State& st, double sliceSec, double t0, double pbud, double endRatio = 0.001) {
  if (N < 2) return;
  double endT = min(SoftDeadlineSec, elapsed() + sliceSec);
  double startT = elapsed();
  double curF = exactF(st, pbud);
  FastAlpha = 1.0 / max(1.0, (double)(Qsum_m + st.Gm));
  long long iter = 0;
  double temp = t0;
  while (true) {
    if ((++iter & 2047) == 0) {
      double now = elapsed();
      if (now > endT) break;
      double frac = sliceSec > 0 ? min(1.0, (now - startT) / sliceSec) : 1.0;
      FastAlpha = 1.0 / max(1.0, (double)(Qsum_m + st.Gm));
      temp = t0 * pow((Abl & 2048) ? 0.02 : endRatio, frac);
    }
    double rt = urand();
    Move m; Delta d; bool ok = false;
    if (rt < 0.55 && !TopIn.empty()) {
      int i = randint(1, N);
      if (Abl & 4194304) {
        double alpha = FastAlpha * 1000.0;
        double bestV = 1e100;
        for (int t = 0; t < 8; ++t) {
          int k = randint(1, N);
          int x0 = st.pi[k];
          double v = 0;
          if (k > 1) v += alpha * Smat[st.pi[k-1] * N + x0] / 1000.0 - 0.002 * Rmat[st.pi[k-1] * N + x0] / 1000.0;
          if (k < N) v += alpha * Smat[x0 * N + st.pi[k+1]] / 1000.0 - 0.002 * Rmat[x0 * N + st.pi[k+1]] / 1000.0;
          if (v < bestV) { bestV = v; i = k; }
        }
      }
      int x = st.pi[i];
      bool after = urand() < 0.5;
      const vector<int>& lst = after ? TopIn[x] : TopOut[x];
      if (lst.empty()) continue;
      int y = lst[min((int)lst.size() - 1, (int)(pow(urand(), 2.0) * lst.size()))];
      if (y == x) continue;
      int py = st.pos[y];
      int j = after ? py + (py < i ? 1 : 0) : py - (py > i ? 1 : 0);
      if (Abl & 256) {
        int lo = Lwin[x], hi = Rwin[x];
        for (int u : Preds[x]) lo = max(lo, st.pos[u] + 1);
        for (int v : Succs[x]) hi = min(hi, st.pos[v] - 1);
        j = min(max(j, lo), hi);
      }
      if (j < 1 || j > N || j == i) continue;
      ok = relocateSA(st, i, j, d);
      m = Move{0, i, j, 1, 0, d};
    } else if (rt < ((Abl & 256) ? 0.75 : 0.80)) {
      int i = randint(1, N);
      int x = st.pi[i];
      int lo = Lwin[x], hi = Rwin[x];
      for (int u : Preds[x]) lo = max(lo, st.pos[u] + 1);
      for (int v : Succs[x]) hi = min(hi, st.pos[v] - 1);
      int j = i + (urand() < 0.5 ? -sampleDist() : sampleDist());
      if (TightScore > 0.55) j = min(max(j, lo), hi);
      if (j < 1 || j > N || j == i) continue;
      ok = relocateSA(st, i, j, d);
      m = Move{0, i, j, 1, 0, d};
    } else if (rt < 0.80) {
      int i = randint(1, N);
      int j = i + (urand() < 0.5 ? -sampleDist() : sampleDist());
      if (j < 1 || j > N || j == i) continue;
      ok = swapSA(st, i, j, d);
      m = Move{1, min(i, j), max(i, j), 1, 0, d};
    } else if (rt < 0.95) {
      int L = urand() < 0.7 ? 2 : 3;
      if (L > N) continue;
      int i = randint(1, N - L + 1);
      int s = i + (urand() < 0.5 ? -sampleDist() : sampleDist());
      if (s < 1 || s + L - 1 > N || s == i) continue;
      ok = oroptSA(st, i, L, s, d);
      m = Move{2, i, s, L, 0, d};
    } else {
      int i = randint(1, N);
      int len = 2 + (int)(pow(urand(), 2.0) * min(N - 1, 60));
      int j = i + len - 1;
      if (j > N) continue;
      ok = reversalSA(st, i, j, d);
      m = Move{3, i, j, 1, 0, d};
    }
    if (!ok) continue;
    double df = deltaF(d, st, pbud);
    if (df < 0 && urand() >= ((Abl & 2097152) ? expf((float)(df / temp)) : exp(df / temp))) continue;
    applyMovePi(st.pi, m);
    st.Gm += d.dGm; st.Em += d.dEm; st.Cost += d.dCost;
    int lo = min(m.i, m.j), hi = max(m.i, m.j) + (m.type == 2 ? m.L - 1 : 0);
    refreshPosRange(st, lo, hi);
    curF += df;
    if ((st.Cost <= Bv && curF > BestFeasF) || st.Cost < BestPWCost)
      updateBest(st);
  }
  evaluate(st);
  updateBest(st);
}
static void perturb(State& st, int k) {
  int done = 0, attempts = 0;
  while (done < k && attempts < k * 30 + 30) {
    ++attempts;
    int i = randint(1, N);
    int j = i + (urand() < 0.5 ? -sampleDist() : sampleDist());
    if (j < 1 || j > N || j == i) continue;
    Delta d;
    if (!relocateSA(st, i, j, d)) continue;
    Move m{0, i, j, 1, 0, d};
    applyMovePi(st.pi, m);
    ++done;
  }
  evaluate(st);
}
static bool segmentReopt(State& st, int l, int len, double pbud,
            double alphaMul = 1.0, double costMul = 1.0) {
  if (len < 2 || l < 1 || l + len - 1 > N || len > 16 || N > 512) return false;
  int seg[16];
  int idxOf[512];
  for (int i = 0; i < N; ++i) idxOf[i] = -1;
  for (int t = 0; t < len; ++t) { seg[t] = st.pi[l + t]; idxOf[seg[t]] = t; }
  int predMask[16] = {0};
  for (int t = 0; t < len; ++t)
    for (int u : Preds[seg[t]]) if (idxOf[u] >= 0) predMask[t] |= 1 << idxOf[u];
  int prevNode = l > 1 ? st.pi[l - 1] : -1;
  int nextNode = l + len <= N ? st.pi[l + len] : -1;
  double alpha = alphaMul / max(1.0, (Qsum_m + st.Gm) / 1000.0);
  double costCoeff = costMul * (1.0 + (st.Cost > Bv ? pbud : 0.0)) * InvB;
  double ev[16][16], startVal[16], endVal[16];
  for (int a = 0; a < len; ++a) {
    startVal[a] = prevNode >= 0
      ? alpha * Smat[prevNode * N + seg[a]] / 1000.0
       - 0.002 * Rmat[prevNode * N + seg[a]] / 1000.0 : 0.0;
    endVal[a] = nextNode >= 0
      ? alpha * Smat[seg[a] * N + nextNode] / 1000.0
       - 0.002 * Rmat[seg[a] * N + nextNode] / 1000.0 : 0.0;
    for (int b = 0; b < len; ++b)
      ev[a][b] = alpha * Smat[seg[a] * N + seg[b]] / 1000.0
          - 0.002 * Rmat[seg[a] * N + seg[b]] / 1000.0;
  }
  int M = 1 << len;
  static vector<double> dp;
  static vector<signed char> parent;
  static vector<int> sumO, popcnt;
  dp.assign((size_t)M * len, -1e100);
  parent.assign((size_t)M * len, -1);
  sumO.assign(M, 0); popcnt.assign(M, 0);
  for (int mask = 1; mask < M; ++mask) {
    int b = __builtin_ctz((unsigned)mask);
    int pm = mask ^ (1 << b);
    popcnt[mask] = popcnt[pm] + 1;
    sumO[mask] = sumO[pm] + Ov[seg[b]];
  }
  for (int mask = 0; mask < M; ++mask) {
    int pos = l + popcnt[mask];
    if (pos >= l + len) continue;
    int elig[16], ec = 0;
    for (int j = 0; j < len; ++j) {
      if (mask & (1 << j)) continue;
      if ( (predMask[j] & mask) != predMask[j]) continue;
      int node = seg[j];
      if (pos < Lwin[node] || pos > Rwin[node]) continue;
      elig[ec++] = j;
    }
    if (ec == 0) continue;
    if (mask == 0) {
      for (int t = 0; t < ec; ++t) {
        int j = elig[t];
        dp[(size_t)(1 << j) * len + j] = startVal[j];
      }
      continue;
    }
    double so = sumO[mask];
    for (int last = 0; last < len; ++last) {
      if (!(mask & (1 << last))) continue;
      double cur = dp[(size_t)mask * len + last];
      if (cur <= -1e99) continue;
      for (int t = 0; t < ec; ++t) {
        int j = elig[t];
        double val = cur + ev[last][j]
             - costCoeff * (double)Pin[seg[j]] * so;
        size_t id = (size_t)(mask | (1 << j)) * len + j;
        if (val > dp[id]) { dp[id] = val; parent[id] = (signed char)last; }
      }
    }
  }
  int full = M - 1, bestLast = -1;
  double bestVal = -1e100;
  for (int last = 0; last < len; ++last) {
    double v = dp[(size_t)full * len + last];
    if (v <= -1e99) continue;
    v += endVal[last];
    if (v > bestVal) { bestVal = v; bestLast = last; }
  }
  if (bestLast < 0) return false;
  int newSeg[16];
  int mask = full, cur = bestLast;
  for (int k = len - 1; k >= 0; --k) {
    newSeg[k] = seg[cur];
    int p = parent[(size_t)mask * len + cur];
    mask ^= 1 << cur;
    cur = p;
  }
  bool same = true;
  for (int t = 0; t < len; ++t) if (newSeg[t] != seg[t]) same = false;
  if (same) return false;
  State cand = st;
  for (int t = 0; t < len; ++t) cand.pi[l + t] = newSeg[t];
  evaluate(cand);
  if (exactF(cand, pbud) <= exactF(st, pbud) + 1e-12) return false;
  if (!precWinFeasible(cand)) return false;
  st = cand;
  updateBest(st);
  return true;
}
static void buildTop(double alpha, int Ktop) {
  AlphaEst = alpha;
  OutVal.assign(N, 0.0);
  for (int i = 0; i < N; ++i) {
    int topS[5] = {-1,-1,-1,-1,-1}, topR[5] = {0,0,0,0,0};
    for (int j = 0; j < N; ++j) {
      if (j == i) continue;
      int s = Smat[i * N + j];
      for (int t = 0; t < 5; ++t) if (s > topS[t]) {
        for (int u = 4; u > t; --u) { topS[u] = topS[u - 1]; topR[u] = topR[u - 1]; }
        topS[t] = s; topR[t] = Rmat[i * N + j];
        break;
      }
    }
    double ss = 0, rr = 0; int cnt = 0;
    for (int t = 0; t < 5; ++t) if (topS[t] >= 0) { ss += topS[t]; rr += topR[t]; ++cnt; }
    if (cnt) OutVal[i] = alpha * (ss / cnt) / 1000.0 - 0.002 * (rr / cnt) / 1000.0;
  }
  TopIn.assign(N, {}); TopOut.assign(N, {});
  vector<pair<double,int>> cand;
  cand.reserve(N);
  int K = min(Ktop, max(0, N - 1));
  for (int i = 0; i < N; ++i) {
    cand.clear();
    for (int j = 0; j < N; ++j) if (j != i)
      cand.push_back({alpha * Smat[j * N + i] - 0.002 * Rmat[j * N + i], j});
    if (K > 0) partial_sort(cand.begin(), cand.begin() + K, cand.end(),
          [](const pair<double,int>& a, const pair<double,int>& b){ return a.first > b.first; });
    for (int t = 0; t < K; ++t) TopIn[i].push_back(cand[t].second);
    cand.clear();
    for (int j = 0; j < N; ++j) if (j != i)
      cand.push_back({alpha * Smat[i * N + j] - 0.002 * Rmat[i * N + j], j});
    if (K > 0) partial_sort(cand.begin(), cand.begin() + K, cand.end(),
          [](const pair<double,int>& a, const pair<double,int>& b){ return a.first > b.first; });
    for (int t = 0; t < K; ++t) TopOut[i].push_back(cand[t].second);
  }
}
static vector<int> pathCoverSucc(double alpha, double costW) {
  struct E { double v; int i, j; };
  vector<E> edges;
  edges.reserve((size_t)N * 24);
  vector<pair<double,int>> cand;
  cand.reserve(N);
  long long pinTot = 0;
  for (int i = 0; i < N; ++i) pinTot += Pin[i];
  for (int i = 0; i < N; ++i) {
    cand.clear();
    for (int j = 0; j < N; ++j) if (j != i)
      cand.push_back({alpha * Smat[i * N + j] / 1000.0 - 0.002 * Rmat[i * N + j] / 1000.0, j});
    int K = min(24, max(0, N - 1));
    if (K > 0) partial_sort(cand.begin(), cand.begin() + K, cand.end(),
          [](const pair<double,int>& a, const pair<double,int>& b){ return a.first > b.first; });
    for (int t = 0; t < K; ++t) {
      int j = cand[t].second;
      double v = cand[t].first - costW * InvB * (double)Ov[i] * (double)Pin[j] * 0.0;
      edges.push_back({v, i, j});
    }
  }
  sort(edges.begin(), edges.end(), [](const E& a, const E& b){ return a.v > b.v; });
  vector<int> succ(N, -1), pred(N, -1), pathOf(N), head(N), tail(N), plen(N, 1);
  vector<int> lo(N), hi(N);
  vector<vector<int>> members(N);
  vector<vector<unsigned long long>> memBits(N, vector<unsigned long long>(Words, 0));
  vector<vector<unsigned long long>> ancBits(N, vector<unsigned long long>(Words, 0));
  for (int i = 0; i < N; ++i) {
    pathOf[i] = head[i] = tail[i] = i;
    members[i] = {i};
    lo[i] = Lwin[i]; hi[i] = Rwin[i];
    memBits[i][i >> 6] |= 1ULL << (i & 63);
    for (int w = 0; w < Words; ++w) ancBits[i][w] = AncBits[(size_t)i * Words + w];
  }
  for (auto& e : edges) {
    int i = e.i, j = e.j;
    if (succ[i] != -1 || pred[j] != -1) continue;
    int A = pathOf[i], B = pathOf[j];
    if (A == B || tail[A] != i || head[B] != j) continue;
    bool conflict = false;
    for (int w = 0; w < Words; ++w)
      if (ancBits[A][w] & memBits[B][w]) { conflict = true; break; }
    if (conflict) continue;
    int nlo = max(lo[A], lo[B] - plen[A]);
    int nhi = min(hi[A], hi[B] - plen[A]);
    if (nlo > nhi) continue;
    succ[i] = j; pred[j] = i;
    for (int x : members[B]) { pathOf[x] = A; members[A].push_back(x); }
    members[B].clear();
    for (int w = 0; w < Words; ++w) {
      memBits[A][w] |= memBits[B][w];
      ancBits[A][w] |= ancBits[B][w];
    }
    tail[A] = tail[B]; plen[A] += plen[B]; lo[A] = nlo; hi[A] = nhi;
  }
  return succ;
}
static bool applyIfGood(State& st, const Move& m, const Delta& d, double pbud) {
  if (deltaF(d, st, pbud) <= 1e-12) return false;
  applyMovePi(st.pi, m);
  st.Gm += d.dGm; st.Em += d.dEm; st.Cost += d.dCost;
  int lo = min(m.i, m.j), hi = max(m.i, m.j) + (m.type == 2 ? m.L - 1 : 0);
  refreshPosRange(st, lo, hi);
  return true;
}
static void hillCand(State& st, double deadline, double pbud) {
  updateBest(st);
  for (int pass = 0; pass < 60; ++pass) {
    if (elapsed() > deadline) break;
    bool improved = false;
    for (int i = 1; i <= N; ++i) {
      if ((i & 63) == 0 && elapsed() > deadline) break;
      int x = st.pi[i];
      int targets[48]; int tc = 0;
      auto addT = [&](int j) {
        if (j < 1 || j > N || j == i) return;
        for (int t = 0; t < tc; ++t) if (targets[t] == j) return;
        if (tc < 48) targets[tc++] = j;
      };
      for (int a : TopIn[x]) { int pa = st.pos[a]; addT(pa < i ? pa + 1 : pa); }
      for (int b : TopOut[x]) { int pb = st.pos[b]; addT(pb > i ? pb - 1 : pb); }
      for (int dlt = -8; dlt <= 8; ++dlt) addT(i + dlt);
      for (int t = 0; t < tc; ++t) {
        Delta d;
        if (relocateSA(st, i, targets[t], d) &&
            applyIfGood(st, Move{0, i, targets[t], 1, 0, d}, d, pbud)) {
          improved = true; break;
        }
      }
      if (st.pi[i] != x) continue;
      int swaps[20]; int sc = 0;
      auto addS = [&](int y) {
        int py = st.pos[y];
        if (py == i) return;
        for (int t = 0; t < sc; ++t) if (swaps[t] == py) return;
        if (sc < 20) swaps[sc++] = py;
      };
      for (int a : TopIn[x]) addS(a);
      for (int b : TopOut[x]) addS(b);
      for (int t = 0; t < sc; ++t) {
        Delta d;
        int j = swaps[t];
        if (swapSA(st, i, j, d) &&
            applyIfGood(st, Move{1, min(i, j), max(i, j), 1, 0, d}, d, pbud)) {
          improved = true; break;
        }
      }
    }
    for (int L = 2; L <= 3 && elapsed() <= deadline; ++L) {
      for (int i = 1; i + L - 1 <= N; ++i) {
        int first = st.pi[i], last = st.pi[i + L - 1];
        int targets[24]; int tc = 0;
        auto addT = [&](int s) {
          if (s < 1 || s + L - 1 > N || s == i) return;
          for (int t = 0; t < tc; ++t) if (targets[t] == s) return;
          if (tc < 24) targets[tc++] = s;
        };
        for (int a : TopIn[first]) { int pa = st.pos[a]; addT(pa < i ? pa + 1 : pa); }
        for (int b : TopOut[last]) { int pb = st.pos[b]; addT(pb > i ? pb - L : pb - L + 1); }
        for (int dlt = -6; dlt <= 6; ++dlt) addT(i + dlt);
        for (int t = 0; t < tc; ++t) {
          Delta d;
          if (oroptSA(st, i, L, targets[t], d) &&
              applyIfGood(st, Move{2, i, targets[t], L, 0, d}, d, pbud)) {
            improved = true; break;
          }
        }
      }
    }
    evaluate(st);
    updateBest(st);
    if (!improved) break;
  }
  evaluate(st);
  updateBest(st);
}
static int segmentRand(State& st, double deadline, double pbud) {
  if (N < 4) return 0;
  int impr = 0;
  double alpha = 1.0 / max(1.0, (Qsum_m + st.Gm) / 1000.0);
  while (elapsed() < deadline) {
    int len = TightScore > 0.55
      ? 7 + (int)(pow(urand(), 1.5) * 6.0)
      : 10 + (int)(pow(urand(), 1.5) * 7.0);
    len = min(len, N);
    int l;
    if (urand() < 0.6 && N > len) {
      int bestK = 1; double bestV = 1e100;
      for (int t = 0; t < 24; ++t) {
        int k = randint(1, N - 1);
        int a = st.pi[k], b = st.pi[k + 1];
        double v = alpha * Smat[a * N + b] - 0.002 * Rmat[a * N + b];
        if (v < bestV) { bestV = v; bestK = k; }
      }
      l = min(max(1, bestK - len / 2), N - len + 1);
    } else {
      l = randint(1, N - len + 1);
    }
    double am = urand() < 0.25 ? (urand() < 0.5 ? 0.5 : 2.0) : 1.0;
    double cm = urand() < 0.2 ? (urand() < 0.5 ? 0.3 : 3.0) : 1.0;
    if (segmentReopt(st, l, len, pbud, am, cm)) ++impr;
  }
  return impr;
}
static unsigned long long stateHash(const State& st) {
  unsigned long long h = 1469598103934665603ULL;
  for (int k = 1; k <= N; ++k) { h ^= (unsigned long long)(st.pi[k] + 1); h *= 1099511628211ULL; }
  return h;
}

static void poolInsert(vector<State>& pool, const State& st, int cap) {
  if (!precWinFeasible(st)) return;
  unsigned long long h = stateHash(st);
  for (auto& s : pool) if (stateHash(s) == h) return;
  pool.push_back(st);
  sort(pool.begin(), pool.end(), [](const State& a, const State& b) {
    return exactF(a, 3.0) > exactF(b, 3.0);
  });
  if ((int)pool.size() > cap) pool.resize(cap);
}
static bool HaveRepairBest = false;
static State RepairBest;
static long long RepairBestViol = (long long)4e18;
static void violationCounts(const State& s, long long& pv, long long& wv) {
  pv = 0; wv = 0;
  for (auto& e : Edges) if (s.pos[e.first] >= s.pos[e.second]) ++pv;
  for (int k = 1; k <= N; ++k) {
    int a = s.pi[k];
    if (k < Lorig[a]) wv += Lorig[a] - k;
    if (k > Rorig[a]) wv += k - Rorig[a];
  }
}
static bool repair(State& st, double sliceSec) {
  evaluate(st);
  long long pv, wv;
  violationCounts(st, pv, wv);
  double endT = min(SoftDeadlineSec, elapsed() + sliceSec);
  double startT = elapsed();
  long long iter = 0, sinceBest = 0;
  double temp = 8.0;
  vector<pair<int,int>> badEdges;
  vector<int> badWin;
  auto refreshBad = [&]() {
    badEdges.clear(); badWin.clear();
    for (auto& e : Edges) if (st.pos[e.first] >= st.pos[e.second]) badEdges.push_back(e);
    for (int k = 1; k <= N; ++k) {
      int a = st.pi[k];
      if (k < Lorig[a] || k > Rorig[a]) badWin.push_back(a);
    }
  };
  refreshBad();
  auto storeBest = [&]() {
    long long cpv, cwv;
    State chk = st; evaluate(chk);
    violationCounts(chk, cpv, cwv);
    long long tot = cpv * 1000 + cwv;
    if (tot < RepairBestViol) {
      RepairBestViol = tot;
      RepairBest = chk;
      HaveRepairBest = true;
      sinceBest = 0;
    }
  };
  storeBest();
  while (pv + wv > 0) {
    if ((++iter & 1023) == 0) {
      double now = elapsed();
      if (now > endT) break;
      double frac = sliceSec > 0 ? min(1.0, (now - startT) / sliceSec) : 1.0;
      temp = 8.0 * pow(0.02 / 8.0, frac);
      refreshBad();
      if (sinceBest > 60000 && HaveRepairBest) {
        st = RepairBest; evaluate(st);
        violationCounts(st, pv, wv);
        refreshBad();
        sinceBest = 0;
        temp = max(temp, 1.0);
      }
    }
    ++sinceBest;
    int i, j;
    double rt = urand();
    if (rt < 0.35 && !badEdges.empty()) {
      auto e = badEdges[randint(0, (int)badEdges.size() - 1)];
      if (st.pos[e.first] < st.pos[e.second]) continue;
      if (urand() < 0.5) { i = st.pos[e.first]; j = st.pos[e.second]; }
      else               { i = st.pos[e.second]; j = st.pos[e.first]; }
    } else if (rt < 0.55 && !badWin.empty()) {
      int a = badWin[randint(0, (int)badWin.size() - 1)];
      i = st.pos[a];
      if (i < Lorig[a]) j = min(N, Lorig[a] + randint(0, 2));
      else if (i > Rorig[a]) j = max(1, Rorig[a] - randint(0, 2));
      else continue;
    } else {
      i = randint(1, N);
      j = i + (urand() < 0.5 ? -sampleDist() : sampleDist());
    }
    if (j < 1 || j > N || j == i) continue;
    int x = st.pi[i];
    Delta d; long long dPv = 0, dWv = 0;
    auto winViol = [&](int node, int p) {
      return max(0, Lorig[node] - p) + max(0, p - Rorig[node]);
    };
    dWv += winViol(x, j) - winViol(x, i);
    if (j > i) {
      for (int k = i + 1; k <= j; ++k) {
        int y = st.pi[k];
        if (DirectMat[x * N + y]) ++dPv;
        if (DirectMat[y * N + x]) --dPv;
        dWv += winViol(y, k - 1) - winViol(y, k);
        d.dCost += (long long)Pin[x] * Ov[y] - (long long)Ov[x] * Pin[y];
      }
    } else {
      for (int k = j; k < i; ++k) {
        int y = st.pi[k];
        if (DirectMat[y * N + x]) ++dPv;
        if (DirectMat[x * N + y]) --dPv;
        dWv += winViol(y, k + 1) - winViol(y, k);
        d.dCost += (long long)Ov[x] * Pin[y] - (long long)Pin[x] * Ov[y];
      }
    }
    relocateAdj(st, i, j, d);
    double dObj = -50.0 * dPv - 10.0 * dWv + 0.01 * deltaF(d, st, 3.0);
    if (dObj < 0 && urand() >= exp(dObj / temp)) continue;
    Move m{0, i, j, 1, 0, d};
    applyMovePi(st.pi, m);
    st.Gm += d.dGm; st.Em += d.dEm; st.Cost += d.dCost;
    pv += dPv; wv += dWv;
    refreshPosRange(st, min(i, j), max(i, j));
    if (pv * 1000 + wv < RepairBestViol) storeBest();
  }
  evaluate(st);
  violationCounts(st, pv, wv);
  if (pv + wv == 0 && precWinFeasible(st)) { updateBest(st); return true; }
  if (HaveRepairBest && precWinFeasible(RepairBest)) {
    st = RepairBest; updateBest(st); return true;
  }
  return false;
}
struct Scanner {
  string buf; size_t p = 0;
  Scanner() {
    char tmp[1 << 16];
    size_t n;
    while ((n = fread(tmp, 1, sizeof(tmp), stdin)) > 0) buf.append(tmp, n);
  }
  void skip() { while (p < buf.size() && isspace((unsigned char)buf[p])) ++p; }
  long long nextLong() {
    skip();
    bool neg = false;
    if (p < buf.size() && buf[p] == '-') { neg = true; ++p; }
    long long v = 0;
    while (p < buf.size() && isdigit((unsigned char)buf[p])) v = v * 10 + (buf[p++] - '0');
    return neg ? -v : v;
  }
  int nextMilli() {
    skip();
    bool neg = false;
    if (p < buf.size() && buf[p] == '-') { neg = true; ++p; }
    long long v = 0;
    while (p < buf.size() && isdigit((unsigned char)buf[p])) v = v * 10 + (buf[p++] - '0');
    v *= 1000;
    if (p < buf.size() && buf[p] == '.') {
      ++p;
      int frac = 0, digits = 0;
      while (p < buf.size() && isdigit((unsigned char)buf[p]) && digits < 3) {
        frac = frac * 10 + (buf[p++] - '0'); ++digits;
      }
      while (p < buf.size() && isdigit((unsigned char)buf[p])) ++p;
      while (digits < 3) { frac *= 10; ++digits; }
      v += frac;
    }
    return (int)(neg ? -v : v);
  }
};
int main(int argc, char** argv) {
  TStart = chrono::steady_clock::now();
  if (argc > 1) TimeLimitSec = atof(argv[1]);
  if (argc > 2) Abl = atoi(argv[2]);
  if (TimeLimitSec <= 0) TimeLimitSec = 4.5;
  SoftDeadlineSec = max(0.01, TimeLimitSec - 0.05);
  Scanner sc;
  N = (int)sc.nextLong();
  if (N <= 0) return 0;
  L0v = sc.nextLong();
  Bv = sc.nextLong();
  InvB = Bv > 0 ? 1.0 / (double)Bv : 0.0;
  Qm.resize(N); Ov.resize(N); Pin.resize(N); Pout.resize(N);
  for (int i = 0; i < N; ++i) {
    Qm[i] = sc.nextMilli();
    Ov[i] = (int)sc.nextLong();
    Pin[i] = (int)sc.nextLong();
    Pout[i] = (int)sc.nextLong();
    Qsum_m += Qm[i];
  }
  Smat.resize((size_t)N * N); Rmat.resize((size_t)N * N);
  long long sumS = 0;
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j) { Smat[i * N + j] = sc.nextMilli(); sumS += Smat[i * N + j]; }
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j) Rmat[i * N + j] = sc.nextMilli();
  int M = (int)sc.nextLong();
  Preds.assign(N, {}); Succs.assign(N, {});
  DirectMat.assign((size_t)N * N, 0);
  for (int t = 0; t < M; ++t) {
    int u = (int)sc.nextLong() - 1, v = (int)sc.nextLong() - 1;
    if (u < 0 || u >= N || v < 0 || v >= N || u == v || DirectMat[u * N + v]) continue;
    Edges.push_back({u, v});
    Preds[v].push_back(u);
    Succs[u].push_back(v);
    DirectMat[u * N + v] = 1;
  }
  Lwin.resize(N); Rwin.resize(N);
  for (int i = 0; i < N; ++i) {
    Lwin[i] = (int)sc.nextLong();
    Rwin[i] = (int)sc.nextLong();
  }
  Lorig = Lwin; Rorig = Rwin;
  if (N == 1) { printf("1\n"); return 0; }
  unsigned long long seed = 20261217ULL ^ (unsigned long long)N * 1000003ULL
    ^ (unsigned long long)(Bv & 0xffffffffULL) ^ (unsigned long long)sumS;
  Rng.seed((unsigned int)seed);
  vector<int> topo = topoOrder(0);
  TopoOrder = topo;
  {
    vector<int> est(N), lst(N);
    for (int ti = 0; ti < N; ++ti) {
      int u = topo[ti];
      int e = Lorig[u];
      for (int pr : Preds[u]) e = max(e, est[pr] + 1);
      est[u] = e;
    }
    for (int ti = N - 1; ti >= 0; --ti) {
      int u = topo[ti];
      int l = Rorig[u];
      for (int su : Succs[u]) l = min(l, lst[su] - 1);
      lst[u] = l;
    }
    for (int i = 0; i < N; ++i) {
      if (est[i] <= lst[i]) { Lwin[i] = est[i]; Rwin[i] = lst[i]; }
    }
  }
  {
    double avgW = 0;
    for (int i = 0; i < N; ++i) avgW += (Rwin[i] - Lwin[i]);
    avgW /= max(1, N);
    double winTight = 1.0 - min(1.0, avgW / max(1, N));
    double precTight = min(1.0, (double)Edges.size() / max(1.0, 4.0 * N));
    TightScore = 0.7 * winTight + 0.3 * precTight;
  }
  Words = (N + 63) / 64;
  DescBits.assign((size_t)N * Words, 0);
  AncBits.assign((size_t)N * Words, 0);
  for (int ti = N - 1; ti >= 0; --ti) {
    int u = topo[ti];
    for (int v : Succs[u]) {
      DescBits[(size_t)u * Words + (v >> 6)] |= 1ULL << (v & 63);
      for (int w = 0; w < Words; ++w) DescBits[(size_t)u * Words + w] |= DescBits[(size_t)v * Words + w];
    }
  }
  for (int ti = 0; ti < N; ++ti) {
    int u = topo[ti];
    for (int v : Succs[u]) {
      AncBits[(size_t)v * Words + (u >> 6)] |= 1ULL << (u & 63);
      for (int w = 0; w < Words; ++w) AncBits[(size_t)v * Words + w] |= AncBits[(size_t)u * Words + w];
    }
  }
  Crit.assign(N, 0);
  for (int ti = N - 1; ti >= 0; --ti) {
    int u = topo[ti];
    for (int v : Succs[u]) Crit[u] = max(Crit[u], Crit[v] + 1);
  }
  double avgS = N > 1 ? (double)sumS / 1000.0 / ((double)N * (N - 1)) : 0.0;
  double Gest = (N - 1) * avgS;
  AlphaEst = 1.0 / max(1.0, Qsum_m / 1000.0 + Gest);
  buildTop(AlphaEst, 8);
  vector<State> pool;
  {
    vector<ConstructParams> presets = {
      {1, 1, 0.3, 0.5, 0.2, 0.0, 1},
      {0.3, 3, 0.1, 1.0, 0.2, 0.0, 1},
      {3, 0.3, 0.5, 0.5, 0.2, 0.0, 1},
      {0, 1, 0, 2.0, 0.5, 0.0, 1},
      {1, 10, 0, 1.0, 0.2, 0.1, 3},
      {5, 1, 0.8, 0.2, 0, 0.1, 3},
    };
    int targetAttempts = N >= 300 ? 36 : (N >= 100 ? 60 : 160);
    if (TightScore > 0.55) targetAttempts *= 3;
    double phaseEnd = min(SoftDeadlineSec,
      max(0.04, TimeLimitSec * (TightScore > 0.55 ? 0.14 : 0.07)));
    int attempts = 0;
    while (attempts < targetAttempts) {
      if (attempts >= (int)presets.size() && elapsed() > phaseEnd) break;
      if (elapsed() > SoftDeadlineSec) break;
      ConstructParams prm;
      if (attempts < (int)presets.size()) prm = presets[attempts];
      else {
        auto logU = [](double lo, double hi) {
          return exp(log(lo) + urand() * (log(hi) - log(lo)));
        };
        prm.gW = logU(0.15, 6.0);
        prm.costW = logU(0.15, 6.0);
        if (urand() < 0.15) prm.costW = logU(6.0, 30.0);
        prm.outW = urand() * 0.9;
        prm.urgW = urand() * 2.0;
        prm.critW = urand() * 1.0;
        prm.noise = urand() * 0.6;
        prm.topK = randint(2, 8);
      }
      State st;
      if (constructGreedy(prm, st) && precWinFeasible(st)) {
        updateBest(st);
        poolInsert(pool, st, 28);
      }
      ++attempts;
    }
  }
  for (int mode = 0; mode < 5; ++mode) {
    State st;
    if (constructByKey(mode, 0.0, st)) { updateBest(st); poolInsert(pool, st, 28); }
  }
  for (int t = 0; t < 6; ++t) {
    State st;
    if (constructByKey(t % 2, 0.05 + 0.1 * urand(), st)) { updateBest(st); poolInsert(pool, st, 28); }
  }
  if (!(Abl & 1) && N >= 8 && elapsed() < TimeLimitSec * 0.16) {
    double ams[3] = {0.3, 1.0, 3.0};
    double lws[3] = {0.01, 0.01, 0.01};
    double baseAlpha = AlphaEst;
    for (int t = 0; t < 1; ++t) {
      if (elapsed() > TimeLimitSec * 0.14) break;
      GuideSucc = pathCoverSucc(baseAlpha * ams[t], 1.0);
      GuidePos.clear();
      ConstructParams prm;
      prm.gW = 1.0; prm.costW = 1.0; prm.outW = 0.3; prm.urgW = 0.8;
      prm.critW = 0.2; prm.noise = 0.05; prm.topK = 3; prm.linkW = lws[t];
      State st;
      if (constructGreedy(prm, st) && precWinFeasible(st)) {
        updateBest(st); poolInsert(pool, st, 28);
      }
    }
    GuideSucc.clear();
  }
  if (N <= 18 && elapsed() < SoftDeadlineSec - 0.05) {
    double alpha0 = AlphaEst;
    if (HaveBestPW) alpha0 = 1.0 / max(1.0, (Qsum_m + BestPW.Gm) / 1000.0);
    vector<pair<double,double>> combos;
    combos.push_back({1.0, 1.0});
    combos.push_back({0.5, 1.0});
    combos.push_back({2.0, 1.0});
    combos.push_back({1.0, 3.0});
    combos.push_back({0.25, 1.0});
    combos.push_back({4.0, 1.0});
    combos.push_back({1.0, 10.0});
    combos.push_back({0.5, 3.0});
    combos.push_back({2.0, 3.0});
    combos.push_back({1.0, 30.0});
    combos.push_back({1.0, 100.0});
    int maxCombos = N <= 14 ? 11 : (N <= 16 ? 8 : 5);
    double dpStart = elapsed();
    for (int ci = 0; ci < min(maxCombos, (int)combos.size()); ++ci) {
      if (ci > 0) {
        double perIter = (elapsed() - dpStart) / ci;
        if (elapsed() + perIter > SoftDeadlineSec - 0.1) break;
      }
      State st;
      if (solveDP(alpha0 * combos[ci].first, combos[ci].second, st)) {
        updateBest(st);
        poolInsert(pool, st, 28);
      }
    }
  }
  if (pool.empty()) {
    double rescueEnd = max(elapsed(), SoftDeadlineSec - 0.03);
    int round = 0;
    while (pool.empty() && elapsed() < rescueEnd) {
      double remain = rescueEnd - elapsed();
      {
        ConstructParams prm;
        prm.gW = exp(log(0.1) + urand() * (log(6.0) - log(0.1)));
        prm.costW = exp(log(0.1) + urand() * (log(6.0) - log(0.1)));
        prm.outW = urand() * 0.9;
        prm.urgW = 1.0 + urand() * 4.0;
        prm.critW = urand() * 2.0;
        prm.noise = urand() * 0.8;
        prm.topK = 1;
        State st;
        double slice = min(remain * 0.45, 0.6);
        int branch = round == 0 ? 1000000 : randint(3, 12);
        if (constructDFS(prm, elapsed() + slice, branch, st)) {
          updateBest(st); poolInsert(pool, st, 28); break;
        }
      }
      if (elapsed() >= rescueEnd) break;
      {
        State st = (HaveRepairBest && round % 2 == 1)
          ? RepairBest : makeState(topoOrder(round % 4));
        if (precWinFeasible(st)) { updateBest(st); poolInsert(pool, st, 28); break; }
        double slice = min((rescueEnd - elapsed()) * 0.5, 0.4);
        if (slice > 0.01 && repair(st, slice)) { poolInsert(pool, st, 28); break; }
      }
      for (int t = 0; t < 8 && pool.empty() && elapsed() < rescueEnd; ++t) {
        ConstructParams prm{0.5, 1, 0.2, 5.0, 1.0, 0.4, 6};
        prm.gW = urand() * 3.0; prm.costW = urand() * 3.0;
        State gs;
        if (constructGreedy(prm, gs) && precWinFeasible(gs)) {
          updateBest(gs); poolInsert(pool, gs, 28);
        }
      }
      ++round;
    }
  }
  if (pool.empty()) {
    State st = (HaveRepairBest && precWinFeasible(RepairBest))
      ? RepairBest : makeState(topoOrder(0));
    for (int k = 1; k <= N; ++k) printf("%d%c", st.pi[k] + 1, k == N ? '\n' : ' ');
    return 0;
  }
  if (!(Abl & 8388608) && N >= 40) {
    double msCap = (Abl & 16777216) ? 0.20 : ((Abl & 33554432) ? 0.28 : 0.12);
    while (elapsed() < TimeLimitSec * msCap) {
      ConstructParams prm;
      prm.gW = exp(log(0.15) + urand() * (log(6.0) - log(0.15)));
      prm.costW = exp(log(0.15) + urand() * (log(6.0) - log(0.15)));
      prm.outW = urand() * 0.9; prm.urgW = urand() * 2.0;
      prm.critW = urand(); prm.noise = urand() * 0.6; prm.topK = randint(2, 8);
      State st;
      if (constructGreedy(prm, st) && precWinFeasible(st)) {
        updateBest(st);
        hillCand(st, min(SoftDeadlineSec, elapsed() + TimeLimitSec * 0.012), 1.0);
        poolInsert(pool, st, 28);
      }
    }
  }
  sort(pool.begin(), pool.end(), [](const State& a, const State& b) {
    return exactF(a, 3.0) > exactF(b, 3.0);
  });
  {
    double bestAlpha = AlphaEst;
    if (HaveBestFeas) bestAlpha = 1.0 / max(1.0, (Qsum_m + BestFeas.Gm) / 1000.0);
    else if (HaveBestPW) bestAlpha = 1.0 / max(1.0, (Qsum_m + BestPW.Gm) / 1000.0);
    if (Abl & 64) buildTop(bestAlpha, 8);
    int climbCnt = min<int>(TightScore > 0.55 ? 4 : 2, pool.size());
    double pbuds[8] = {1.0, 3.0, 0.3, 10.0, 1.0, 3.0, 0.3, 10.0};
    for (int t = 0; t < climbCnt; ++t) {
      if (elapsed() > SoftDeadlineSec - 0.02) break;
      State st = pool[t];
      double slice = (N >= 300 ? 0.18 : 0.10) * TimeLimitSec / 4.5
        * (TightScore > 0.55 ? 0.7 : 1.0);
      if (Abl & 4) {
        hillCand(st, min(SoftDeadlineSec, elapsed() + slice), pbuds[t]);
        segmentRand(st, min(SoftDeadlineSec, elapsed() + slice), pbuds[t]);
      } else {
        hillCand(st, min(SoftDeadlineSec, elapsed() + slice), pbuds[t]);
        segmentRand(st, min(SoftDeadlineSec, elapsed() + slice), pbuds[t]);
      }
      pool[t] = st;
      updateBest(st);
    }
    sort(pool.begin(), pool.end(), [](const State& a, const State& b) {
      return exactF(a, 3.0) > exactF(b, 3.0);
    });
  }
  if (!HaveBestFeas && HaveBestPW) {
    double costDeadline = min(SoftDeadlineSec - 0.05,
                 elapsed() + 0.55 * max(0.0, SoftDeadlineSec - elapsed()));
    int round = 0;
    while (!HaveBestFeas && elapsed() < costDeadline) {
      State st;
      if (round == 0) st = BestPW;
      else if (round % 3 == 1 && constructByKey(0, 0.03 * round, st)) { updateBest(st); }
      else { st = BestPW; perturb(st, max(2, N / 50)); }
      double remain = costDeadline - elapsed();
      anneal(st, min(0.3, remain * 0.6), tempScale(st) * 2.0, 100.0);
      if (elapsed() < costDeadline)
        segmentRand(st, min(costDeadline, elapsed() + 0.15), 1000.0);
      if (elapsed() < costDeadline)
        hillCand(st, min(costDeadline, elapsed() + 0.1), 1000.0);
      ++round;
    }
  }
  State cur = HaveBestFeas ? BestFeas : BestPW;
  double sliceSec = (N >= 300 ? 0.5 : (N >= 100 ? 0.25 : 0.12)) * TimeLimitSec / 4.5;
  double pbCycle[6] = {3.0, 10.0, 1.0, 30.0, 3.0, 0.5};
  double pbCycleInfeas[6] = {30.0, 100.0, 10.0, 300.0, 30.0, 100.0};
  if (Abl & 8) { double old[6] = {3.0, 10.0, 1.0, 30.0, 3.0, 0.5};
    for (int t = 0; t < 6; ++t) pbCycle[t] = old[t]; }
  double tCycle[6] = {1.0, 0.6, 1.3, 0.4, 0.9, 1.6};
  int cycle = 0, stagnant = 0;
  double lastBestF = HaveBestFeas ? BestFeasF : -1e100;
  double mainEnd = SoftDeadlineSec - max(0.03, TimeLimitSec * 0.03);
  while (elapsed() < mainEnd) {
    double pbud = HaveBestFeas ? pbCycle[cycle % 6] : pbCycleInfeas[cycle % 6];
    if (Abl & 268435456) pbud *= 0.3;
    if (!(Abl & 536870912)) pbud *= 3.0;
    double t0 = tempScale(cur) * tCycle[cycle % 6];
    double remain = mainEnd - elapsed();
    if (Abl & 512) { anneal(cur, remain, t0, pbud); break; }
    double gfrac = min(1.0, elapsed() / max(0.01, SoftDeadlineSec));
    double chunk = (Abl & 4096) ? min(sliceSec, remain)
      : min(remain, max(sliceSec, remain * ((Abl & 67108864) ? 0.30 : 0.50)));
    if (!(Abl & 16384)) t0 *= 0.5;
    if (Abl & 32768) t0 *= 2.0;
    anneal(cur, chunk, t0 * pow(0.001, gfrac * 0.7), pbud,
      (Abl & 4096) ? 0.001 : 0.18);
    if (!(Abl & 262144) && (cycle % 3 == 0 || (Abl & 134217728)) && elapsed() < mainEnd) {
      double segSlice = min(sliceSec * 0.22, mainEnd - elapsed());
      segmentRand(cur, elapsed() + segSlice, pbud);
    }
    if (!(Abl & 1048576) && (cycle % 3 == 2 || !(Abl & 8)) && elapsed() < mainEnd) {
      double hcSlice = min(sliceSec * 0.18, mainEnd - elapsed());
      hillCand(cur, elapsed() + hcSlice, pbud);
    }
    poolInsert(pool, cur, 28);
    if (!(Abl & 2) && !(Abl & 524288) && (cycle % 3 == 1 || (Abl & 1073741824)) && pool.size() >= 2 && elapsed() < mainEnd) {
      int ia = randint(0, min<int>((int)pool.size() - 1, 7));
      int ib = randint(0, min<int>((int)pool.size() - 1, 15));
      if (ib == ia) ib = (ib + 1) % (int)pool.size();
      const State& A = pool[ia];
      const State& B = pool[ib];
      GuideSucc.assign(N, -1);
      for (int k = 1; k < N; ++k) GuideSucc[A.pi[k]] = A.pi[k + 1];
      GuidePos.assign(N, 0);
      for (int i = 0; i < N; ++i) GuidePos[i] = (A.pos[i] + B.pos[i]) / 2;
      ConstructParams prm;
      prm.gW = 0.7 + urand(); prm.costW = 0.7 + urand(); prm.outW = 0.3;
      prm.urgW = 0.8; prm.critW = 0.2; prm.noise = 0.15; prm.topK = 3;
      prm.linkW = 0.004 + 0.02 * urand(); prm.posW = 0.5 + 2.0 * urand();
      State child;
      if (constructGreedy(prm, child) && precWinFeasible(child)) {
        updateBest(child);
        double cSlice = min(sliceSec * 0.25, mainEnd - elapsed());
        if (cSlice > 0.005) {
          hillCand(child, elapsed() + cSlice, pbud);
          segmentRand(child, min(mainEnd, elapsed() + cSlice * 0.6), pbud);
        }
        poolInsert(pool, child, 28);
        if (exactF(child, 3.0) > exactF(cur, 3.0)) cur = child;
      }
      GuideSucc.clear(); GuidePos.clear();
    }
    double nowBestF = HaveBestFeas ? BestFeasF : -1e100;
    if (nowBestF > lastBestF + 1e-12) { lastBestF = nowBestF; stagnant = 0; }
    else ++stagnant;
    ++cycle;
    if (elapsed() >= mainEnd) break;
    if (stagnant >= 6 && cycle % 8 == 0) {
      ConstructParams prm;
      prm.gW = exp(log(0.15) + urand() * (log(6.0) - log(0.15)));
      prm.costW = exp(log(0.15) + urand() * (log(6.0) - log(0.15)));
      prm.outW = urand() * 0.9; prm.urgW = urand() * 2.0;
      prm.critW = urand(); prm.noise = 0.2 + urand() * 0.5; prm.topK = randint(2, 8);
      State st;
      if (constructGreedy(prm, st)) { updateBest(st); poolInsert(pool, st, 28); cur = st; continue; }
    }
    if (!HaveBestFeas || cycle % 3 == 2 ||
      exactF(cur, 0.0) < (HaveBestFeas ? BestFeasF : -1e100) - 0.05) {
      if (!pool.empty() && (Abl & 128) && urand() < 0.35)
        cur = pool[randint(0, min<int>((int)pool.size() - 1, 9))];
      else
        cur = HaveBestFeas ? BestFeas : BestPW;
    }
    if (!(Abl & 65536)) {
      int kmax = max(4, N / 25);
      int k = randint(max(2, N / 200), kmax);
      if (stagnant > 4) k = min(max(8, N / 10), k * 2);
      perturb(cur, k);
    }
  }
  if (HaveBestFeas && elapsed() < SoftDeadlineSec - 0.005) {
    State st = BestFeas;
    segmentRand(st, min(SoftDeadlineSec, elapsed() + 0.08), 3.0);
    if (elapsed() < SoftDeadlineSec - 0.005)
      hillCand(st, SoftDeadlineSec, 3.0);
  }
  State ans = HaveBestFeas ? BestFeas : BestPW;
  evaluate(ans);
  bool ansOk = precWinFeasible(ans) && (!HaveBestFeas || ans.Cost <= Bv);
  if (!ansOk) {
    State alt = HaveBestPW ? BestPW : ans;
    evaluate(alt);
    if (precWinFeasible(alt)) {
      ans = alt; ansOk = true;
    } else {
      double rescueEnd = TimeLimitSec - 0.02;
      while (!ansOk && elapsed() < rescueEnd) {
        ConstructParams prm{1, 1, 0.3, 3.0, 1.0, 0.5, 1};
        State st;
        if (constructDFS(prm, min(rescueEnd, elapsed() + 0.3), 12, st)) {
          ans = st; ansOk = true; break;
        }
        if (elapsed() >= rescueEnd) break;
        State rs = makeState(topoOrder(0));
        if (repair(rs, min(0.3, rescueEnd - elapsed()))) {
          ans = rs; ansOk = true; break;
        }
      }
      if (!ansOk) ans = makeState(topoOrder(0));
    }
  }
  for (int k = 1; k <= N; ++k) printf("%d%c", ans.pi[k] + 1, k == N ? '\n' : ' ');
  return 0;
}
