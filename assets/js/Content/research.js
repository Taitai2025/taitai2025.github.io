/* Research entries and reviewed public attachments. */
window.RESEARCH_CONTENT = {
  "working": [
    {
      "id": "ritz-minimal-face",
      "zh": "LMSD 在最小活跃谱上的精确速率",
      "en": "Exact convergence rates of fixed-weight LMSD on minimal active spectra",
      "version": "0.3.1",
      "pages": 8,
      "related": [
        "ritz-reuse",
        "lmsd-finite-contraction-time"
      ],
      "groupZh": "谱梯度与 Ritz",
      "groupEn": "Spectral gradients and Ritz values",
      "releaseDate": "2026.12.10",
      "archive": true
    },
    {
      "id": "ritz-reuse",
      "version": "0.3.0",
      "zh": "历史 Ritz 值怎样重用才更快",
      "en": "How often should historical Ritz values be reused?",
      "groupZh": "谱梯度与 Ritz",
      "groupEn": "Spectral gradients and Ritz values",
      "related": [
        "ritz-minimal-face"
      ],
      "pages": 10
    },
    {
      "id": "restart-projected-bb",
      "version": "0.3.0",
      "zh": "二次模型上的梯度重启与投影 BB1",
      "en": "Gradient restart and projected BB1 on quadratic models",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection, and line search",
      "related": [
        "gll-window",
        "gradient-restart-return"
      ],
      "pages": 10
    },
    {
      "id": "gradient-restart-return",
      "version": "0.1",
      "releaseDate": "2026.11.26",
      "zh": "单一弱曲率谱值下的梯度重启时间",
      "en": "Gradient restart near a single weak-curvature eigenvalue",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection, and line search",
      "related": [
        "restart-projected-bb"
      ],
      "pages": 7
    },
    {
      "id": "gll-window",
      "version": "0.3.0",
      "zh": "GLL 线搜索的收敛界与持续回溯",
      "en": "Convergence bounds and persistent backtracking for GLL line search",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection, and line search",
      "related": [
        "restart-projected-bb"
      ],
      "pages": 3
    },
    {
      "id": "pcp-rectangle",
      "version": "1.2",
      "zh": "常数背景上静止矩形目标的 PCP 最优性判据",
      "en": "Exact PCP optimality for a stationary rectangle on a constant background",
      "groupZh": "低秩分解",
      "groupEn": "Low-rank decomposition",
      "related": [
        "pcp-computation"
      ],
      "pages": 9
    },
    {
      "id": "pcp-computation",
      "version": "1.0",
      "pages": 15,
      "zh": "PCP 的等价计算、最优性核验与重复尺度",
      "en": "Equivalent computations, optimality checks, and replication in PCP",
      "groupZh": "低秩分解",
      "groupEn": "Low-rank decomposition",
      "related": [
        "pcp-rectangle"
      ]
    },
    {
      "id": "admm-alternating",
      "version": "1.0",
      "pages": 4,
      "zh": "交替罚参数下的二次 ADMM",
      "en": "Quadratic ADMM with alternating penalty parameters",
      "groupZh": "ADMM 与参数选择",
      "groupEn": "ADMM and parameter choice",
      "related": []
    },
    {
      "id": "periodic-bb",
      "version": "1.1",
      "releaseDate": "2026.11.26",
      "pages": 46,
      "zh": "周期 BB 切换的相位平衡与精确局部速率",
      "en": "Periodic Barzilai–Borwein switching: phase balance and exact local gaps",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "trial-firsthit"
      ]
    },
    {
      "id": "trial-firsthit",
      "version": "1.0",
      "releaseDate": "2026.11.26",
      "pages": 6,
      "zh": "用线搜索试探值重选步长",
      "en": "Choosing a shorter step from a line-search trial value",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "periodic-bb",
        "gll-window"
      ]
    },
    {
      "id": "delayed-design",
      "version": "1.0",
      "releaseDate": "2026.11.26",
      "pages": 60,
      "zh": "滞后乘法更新与实验设计",
      "en": "Certifying delayed multiplicative updates for linear experimental design",
      "groupZh": "最优实验设计",
      "groupEn": "Optimal experimental design",
      "related": []
    },
    {
      "id": "smooth-ritz",
      "version": "1.1",
      "releaseDate": "2026.11.26",
      "pages": 5,
      "zh": "周期 Ritz 步长的光滑非二次实现",
      "en": "Smooth nonquadratic objectives with periodically repeating Ritz steps",
      "groupZh": "谱梯度与 Ritz",
      "groupEn": "Spectral gradients and Ritz values",
      "related": [
        "ritz-minimal-face",
        "ritz-reuse"
      ]
    },
    {
      "id": "coordinate-query",
      "version": "1.1",
      "releaseDate": "2026.11.26",
      "pages": 5,
      "zh": "一次曲率查询如何决定坐标步长",
      "en": "Choosing a coordinate step with one Hessian-vector query",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "trial-firsthit",
        "curvature-query-budget"
      ]
    },
    {
      "id": "curvature-query-budget",
      "zh": "固定方向的曲率查询预算",
      "en": "Query budgets for directional curvature",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "coordinate-query",
        "noisy-missing-curvature"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 12,
      "archive": true
    },
    {
      "id": "certified-chord",
      "version": "1.1",
      "releaseDate": "2026.11.26",
      "pages": 5,
      "zh": "用两个梯度样本判定弦点可停止",
      "en": "A certified stopping point from two gradient samples",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "trial-firsthit",
        "gll-window"
      ]
    },
    {
      "id": "cold-window",
      "version": "1.1",
      "releaseDate": "2026.11.26",
      "pages": 5,
      "zh": "下一步梯度更小，ABBmin1 为何反而晚停",
      "en": "A smaller next gradient norm can delay stopping in ABBmin1",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "trial-firsthit",
        "certified-chord"
      ]
    },
    {
      "id": "cached-design-certificate",
      "zh": "有限实验设计中的滞后拟合与误差证书",
      "en": "An error certificate for cached fits in finite experimental design",
      "groupZh": "最优实验设计",
      "groupEn": "Optimal experimental design",
      "related": [
        "delayed-design"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "threshold-curvature-risk",
      "zh": "阈值选择后的条件曲率估计",
      "en": "Conditional curvature estimation after threshold selection",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 5,
      "archive": true
    },
    {
      "id": "noisy-ritz-history",
      "zh": "带误差的梯度历史与 Ritz 整轮更新",
      "en": "Ritz sweeps from inexact gradient histories",
      "groupZh": "谱梯度与 Ritz",
      "groupEn": "Spectral gradients and Ritz values",
      "related": [
        "ritz-reuse",
        "ritz-minimal-face"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 11,
      "archive": true
    },
    {
      "id": "noisy-missing-curvature",
      "zh": "已知谱重数时未查询方向的曲率误差",
      "en": "Error in unqueried curvature with known spectral multiplicities",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "curvature-query-budget",
        "coordinate-query"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 4,
      "archive": true
    },
    {
      "id": "two-weak-mode-restart",
      "zh": "两模态二次目标的梯度重启时间",
      "en": "Gradient restart times for two-mode quadratics",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection, and line search",
      "related": [
        "gradient-restart-return",
        "continuous-spectrum-restart"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "continuous-spectrum-restart",
      "zh": "固定谱带下的梯度重启与维数",
      "en": "Gradient restart with a fixed spectral band",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection, and line search",
      "related": [
        "gradient-restart-return",
        "two-weak-mode-restart"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 7,
      "archive": true
    },
    {
      "id": "periodic-bb-optimal-word",
      "zh": "周期 BB 切换的最优三次改进系数",
      "en": "The optimal cubic coefficient for periodic BB switching",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "periodic-bb"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 4,
      "archive": true
    },
    {
      "id": "two-point-bb-optimal-selector",
      "zh": "两点谱上 BB1/BB2 切换的最优五步序列",
      "en": "The optimal five-step BB switching schedule on two-point spectra",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "periodic-bb-optimal-word",
        "periodic-bb"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 12,
      "archive": true
    },
    {
      "id": "memory-three-five-point",
      "zh": "三记忆 LMSD 中五点固定线的不可达性",
      "en": "Inaccessibility of a five-point fixed line in three-memory LMSD",
      "groupZh": "谱梯度与 Ritz",
      "groupEn": "Spectral gradients and Ritz",
      "related": [
        "ritz-minimal-face",
        "ritz-reuse",
        "smooth-ritz"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 5,
      "archive": true
    },
    {
      "id": "threshold-binomial-information",
      "zh": "二项阈值选择后的条件信息",
      "en": "Conditional information after binomial threshold selection",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Step design and stopping criteria",
      "related": [
        "threshold-curvature-risk",
        "cold-window"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 7,
      "archive": true
    },
    {
      "id": "large-spectrum-bb-switching",
      "zh": "大谱宽下两点谱 BB 切换的最优指数",
      "en": "The optimal wide-spectrum exponent for two-point BB switching",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "two-point-bb-optimal-selector",
        "periodic-bb-optimal-word"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 8,
      "archive": true
    },
    {
      "id": "separated-mode-restart",
      "zh": "分离曲率尺度下的梯度重启时间",
      "en": "Gradient restart with separated curvature scales",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "two-weak-mode-restart",
        "continuous-spectrum-restart"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 12,
      "archive": true
    },
    {
      "id": "bb-armijo-attracting-cycle",
      "zh": "两特征值 BB 法单调回溯中的吸引四周期",
      "en": "An attracting four-cycle in two-point BB with Armijo backtracking",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "gll-window",
        "smooth-ritz",
        "two-point-bb-optimal-selector"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 8,
      "archive": true
    },
    {
      "id": "bb-two-point-first-hitting",
      "zh": "两特征值下 BB 法的首次达标步数与最速下降法的比较",
      "en": "First hitting times of BB and steepest descent on two-point spectra",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "two-point-bb-optimal-selector",
        "large-spectrum-bb-switching",
        "trial-firsthit"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 10,
      "archive": true
    },
    {
      "id": "admm-residual-feedback",
      "zh": "二次 ADMM 的周期罚参数与残差反馈发散",
      "en": "Periodic penalties and residual-feedback divergence in quadratic ADMM",
      "groupZh": "分裂法与矩阵分解",
      "groupEn": "Splitting and matrix decomposition",
      "related": [
        "admm-alternating",
        "pcp-computation"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 9,
      "archive": true
    },
    {
      "id": "pcp-rectangle-sharp-stability",
      "zh": "静止矩形 PCP 的最优性端点与唯一恢复",
      "en": "Endpoint optimality, uniqueness and sharp stability for rectangular PCP",
      "groupZh": "分裂法与矩阵分解",
      "groupEn": "Splitting and matrix decomposition",
      "related": [
        "pcp-rectangle",
        "pcp-computation",
        "admm-residual-feedback"
      ],
      "version": "0.4",
      "releaseDate": "2026.11.28",
      "pages": 12,
      "archive": true
    },
    {
      "id": "projected-bb-sharp-two-step",
      "zh": "齐次凸锥约束下投影 Barzilai–Borwein 法的收缩与两步回归",
      "en": "Uniform contraction and two-step returns for projected BB",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "restart-projected-bb",
        "bb-armijo-attracting-cycle"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 5,
      "archive": true
    },
    {
      "id": "two-point-restart-rotation",
      "zh": "两点谱梯度重启的无理旋转与精确调用速率",
      "en": "Irrational rotation and gradient-call rates for two-point restart",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "two-weak-mode-restart",
        "continuous-spectrum-restart",
        "separated-mode-restart"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 5,
      "archive": true
    },
    {
      "id": "bounded-delay-bb-sharp-rate",
      "zh": "有界滞后谱步长的尖锐收敛界",
      "en": "Sharp convergence rates for bounded-delay spectral steps",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "two-point-bb-optimal-selector",
        "large-spectrum-bb-switching"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 9,
      "archive": true
    },
    {
      "id": "restart-three-interval-exchange",
      "zh": "三种梯度重启间隔的区间交换与临界速率",
      "en": "Three restart intervals and failure of the critical prefactor",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "two-point-restart-rotation",
        "separated-mode-restart",
        "continuous-spectrum-restart"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "pcp-growth-noise-classification",
      "zh": "矩形 PCP 唯一分解的增长阶与噪声稳定性",
      "en": "Growth exponents and sharp noise rates in rectangular PCP",
      "groupZh": "分裂法与矩阵分解",
      "groupEn": "Splitting and matrix decomposition",
      "related": [
        "pcp-rectangle-sharp-stability",
        "pcp-rectangle",
        "admm-residual-feedback"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 9,
      "archive": true
    },
    {
      "id": "unlimited-lag-bb-sharp-envelope",
      "zh": "无滞后上限谱步长的尖锐最坏界",
      "en": "Sharp worst-case bounds for spectral steps with unlimited lag",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bounded-delay-bb-sharp-rate",
        "bb-two-point-first-hitting",
        "noisy-ritz-history"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.28",
      "pages": 5,
      "archive": true
    },
    {
      "id": "two-spectrum-fixed-orbit-envelope",
      "zh": "两点谱固定轨道的尖锐对数衰减",
      "en": "Sharp logarithmic decay of fixed two-point spectral orbits",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "unlimited-lag-bb-sharp-envelope",
        "bounded-delay-bb-sharp-rate"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 2,
      "archive": true
    },
    {
      "id": "nested-log-delay-envelope",
      "zh": "两点谱无界滞后的迭代对数收敛界",
      "en": "Iterated-log decay for two-point spectral steps with unbounded delays",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "two-spectrum-fixed-orbit-envelope",
        "unlimited-lag-bb-sharp-envelope",
        "bounded-delay-bb-sharp-rate"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "continuous-spectrum-sublinear-delay",
      "zh": "连续谱滞后梯度法及两点谱的尖锐年龄常数",
      "en": "Delayed spectral gradients in Hilbert space and sharp two-point age constants",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bounded-delay-bb-sharp-rate",
        "unlimited-lag-bb-sharp-envelope",
        "nested-log-delay-envelope"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 8,
      "archive": true
    },
    {
      "id": "alternating-bb-fixed-score-potential",
      "zh": "交替 BB 固定谱分数的统一前缀界与零容差势",
      "en": "Uniform prefix bounds and an exact potential for a fixed alternating BB score",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "two-point-bb-optimal-selector",
        "bounded-delay-bb-sharp-rate",
        "bb-three-step-endpoint-extremizers"
      ],
      "version": "0.10",
      "releaseDate": "2026.11.30",
      "pages": 46,
      "archive": true
    },
    {
      "id": "narrow-ritz-slow-block",
      "zh": "四点谱延迟 Ritz 迭代的慢块概率与局部驻留",
      "en": "Slow blocks and local residence for delayed Ritz iterations on four nodes",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "ritz-minimal-face",
        "noisy-ritz-history"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 8,
      "archive": true
    },
    {
      "id": "variable-reuse-spectral-gradient",
      "zh": "高阶谱步长的可变复用与端点渐近",
      "en": "Spectral convergence with variable reuse of an optimized gradient step",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "continuous-spectrum-sublinear-delay",
        "unlimited-lag-bb-sharp-envelope"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 11,
      "archive": true
    },
    {
      "id": "accepted-chord-stopping-certificates",
      "zh": "已接受梯度步内的停止证书",
      "en": "Stopping certificates inside accepted gradient steps",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "certified-chord"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 9,
      "archive": true
    },
    {
      "id": "exact-isospectral-query-recovery",
      "zh": "已知谱时实对称矩阵的精确查询恢复",
      "en": "Exact recovery of symmetric matrices from queries with a known spectrum",
      "groupZh": "查询复杂度与谱方法",
      "groupEn": "Query complexity and spectral methods",
      "related": [
        "curvature-query-budget"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 11,
      "archive": true
    },
    {
      "id": "projected-bb-critical-cone",
      "zh": "投影 BB 在约束驻点附近的局部收缩",
      "en": "Local contraction of projected BB near a constrained stationary point",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "projected-bb-sharp-two-step",
        "restart-projected-bb"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "projected-bb-explicit-critical-cone-rate",
      "zh": "由三步锥收缩得到投影 BB 的局部线性率",
      "en": "A local linear rate for projected BB from a three-update cone contraction",
      "related": [
        "projected-bb-critical-cone",
        "projected-bb1-sharp-threshold"
      ],
      "pages": 5,
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "version": "0.1",
      "releaseDate": "2026.12.10",
      "archive": true
    },
    {
      "id": "convex-cap-conformal-radius",
      "zh": "圆盘凸帽的共形半径",
      "en": "The conformal radius of the unit disk with a convex cap",
      "groupZh": "数值域与共形映射",
      "groupEn": "Numerical ranges and conformal maps",
      "related": [],
      "version": "0.1",
      "releaseDate": "2026.11.28",
      "pages": 6,
      "archive": true
    },
    {
      "id": "bb-three-step-endpoint-extremizers",
      "zh": "三步 BB 谱前缀的端点极值",
      "en": "Endpoint extremizers for a three-step Barzilai–Borwein prefix",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "two-step-bb-warm-ratios",
        "bb112-large-spectrum-support",
        "bb-arbitrary-spectrum-prefix"
      ],
      "version": "0.5",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "bb-critical-dini-prefactor",
      "zh": "BB 割线区间法的临界渐近率与可指定前因子",
      "en": "Critical rate and realizable prefactors for BB interval selection",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "continuous-spectrum-sublinear-delay",
        "bounded-delay-bb-sharp-rate"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 8,
      "archive": true
    },
    {
      "id": "bb-arbitrary-spectrum-prefix",
      "zh": "交替 BB 谱动力学的任意谱统一前缀界",
      "en": "A uniform prefix bound for alternating BB spectral dynamics",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "alternating-bb-fixed-score-potential"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "disk-calculus-scalar-complete-separation",
      "zh": "圆盘函数演算的标量与完全范数分离",
      "en": "Scalar and complete norm separation for a disk functional calculus",
      "groupZh": "数值域与共形映射",
      "groupEn": "Numerical ranges and conformal maps",
      "related": [
        "convex-cap-conformal-radius"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 8,
      "archive": true
    },
    {
      "id": "ritz-vanishing-spectral-support",
      "zh": "Ritz 多项式在谱支撑退化时的极限",
      "en": "Ritz polynomials near loss of spectral support",
      "groupZh": "延迟记忆与 Ritz",
      "groupEn": "Delayed memory and Ritz sweeps",
      "related": [
        "narrow-ritz-slow-block",
        "variable-reuse-spectral-gradient"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "four-node-ritz-residence-law",
      "zh": "四点谱延迟 Ritz 慢块的概率与驻留时间",
      "en": "Slow-block probability and residence time for delayed four-node Ritz iterations",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "narrow-ritz-slow-block",
        "ritz-vanishing-spectral-support"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 9,
      "archive": true
    },
    {
      "id": "four-node-ritz-termination",
      "zh": "普通最速下降初始化下四点延迟 Ritz 迭代的最早终止",
      "en": "Earliest termination of four-node delayed Ritz iteration after a steepest-descent start",
      "version": "0.1",
      "pages": 8,
      "related": [
        "four-node-ritz-residence-law",
        "lmsd-finite-contraction-time",
        "ritz-minimal-face"
      ],
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "releaseDate": "2026.12.10",
      "archive": true
    },
    {
      "id": "alternating-bb-four-phase-sharp-bound",
      "zh": "交替 BB 在大谱宽下的四相位尖锐上界",
      "en": "A sharp bound for period-dividing-four alternating BB at large spectral width",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bb-three-step-endpoint-extremizers",
        "alternating-bb-fixed-score-potential"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 6,
      "archive": true
    },
    {
      "id": "bb1-three-spectrum-root-superlinear",
      "zh": "三谱二次型上真实 BB1 的满支撑根超线性轨道",
      "en": "Full-support root-superlinear trajectories of matched BB1 on a three-eigenvalue quadratic",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bb-three-step-endpoint-extremizers",
        "alternating-bb-four-phase-sharp-bound"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "ritz-finite-width-residence",
      "zh": "四点延迟 Ritz 的有限谱宽与长驻留共同极限",
      "en": "A joint finite-width and long-residence limit for delayed four-node Ritz iterations",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "four-node-ritz-residence-law",
        "narrow-ritz-slow-block",
        "ritz-vanishing-spectral-support"
      ],
      "version": "0.3",
      "releaseDate": "2026.11.29",
      "pages": 13,
      "archive": true
    },
    {
      "id": "gll-bb1-persistent-backtracking",
      "zh": "严格凸二次函数上 BB1 与 GLL 的反复回溯",
      "en": "Persistent GLL backtracking of BB1 on strictly convex quadratics",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "gll-window",
        "gll-two-secant-persistent-backtracking"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 6,
      "archive": true
    },
    {
      "id": "gll-two-secant-persistent-backtracking",
      "zh": "满秩双割线谱梯度法的持续 GLL 回溯",
      "en": "Persistent GLL backtracking for a full-rank two-secant spectral gradient method",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "gll-window",
        "gll-bb1-persistent-backtracking",
        "ritz-minimal-face"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 4,
      "archive": true
    },
    {
      "id": "two-point-bb-five-word-boundary",
      "zh": "两点谱上五步 BB 切换的首次失效界",
      "en": "Bounds on the first loss of optimality of the five-step BB schedule on two-point spectra",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "two-point-bb-optimal-selector",
        "alternating-bb-four-phase-sharp-bound",
        "large-spectrum-bb-switching"
      ],
      "version": "0.5",
      "releaseDate": "2026.11.29",
      "pages": 16,
      "archive": true
    },
    {
      "id": "lmsd-hilbert-explicit-convergence",
      "zh": "Hilbert 空间上延迟 Ritz 扫掠的显式收敛界",
      "en": "Explicit convergence bounds for delayed Ritz gradient sweeps in Hilbert space",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "ritz-minimal-face",
        "ritz-vanishing-spectral-support"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "lmsd-finite-contraction-time",
      "zh": "秩压缩 LMSD 的可计算收缩时间",
      "en": "Computable contraction times for rank-compressed LMSD",
      "version": "0.1",
      "pages": 8,
      "related": [
        "lmsd-hilbert-explicit-convergence",
        "ritz-minimal-face",
        "lmsd-hilbert-strict-rate-gap"
      ],
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "releaseDate": "2026.12.10",
      "archive": true
    },
    {
      "id": "lmsd-hilbert-strict-rate-gap",
      "zh": "延迟 Ritz 扫掠的维数无关严格收敛界",
      "en": "A dimension-independent rate gap for delayed Ritz gradient sweeps",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "lmsd-hilbert-explicit-convergence",
        "ritz-minimal-face",
        "ritz-vanishing-spectral-support"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 11,
      "archive": true
    },
    {
      "id": "four-sweep-ritz-energy-cycles",
      "zh": "四点谱上延迟 Ritz 扫掠的四周期排除",
      "en": "Four-sweep energy cycles on four-point spectra for delayed Ritz gradient descent",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "lmsd-hilbert-strict-rate-gap",
        "ritz-finite-width-residence",
        "ritz-minimal-face"
      ],
      "version": "0.3",
      "releaseDate": "2026.11.29",
      "pages": 13,
      "archive": true
    },
    {
      "id": "spectral-gradient-query-crossings",
      "zh": "历史查询跨越权重与谱梯度的尖锐收敛界",
      "en": "Crossing weights of historical queries and sharp convergence of spectral gradient methods",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "continuous-spectrum-sublinear-delay",
        "bounded-delay-bb-sharp-rate",
        "two-spectrum-fixed-orbit-envelope"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 11,
      "archive": true
    },
    {
      "id": "two-step-bb-warm-ratios",
      "zh": "任意谱区间的两步延迟 BB 尖锐比",
      "en": "Sharp two-step gradient ratios for delayed Barzilai–Borwein methods",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-three-step-endpoint-extremizers",
        "bb-arbitrary-spectrum-prefix"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 11,
      "archive": true
    },
    {
      "id": "variable-reuse-norm-prefactors",
      "zh": "变复用谱步长的梯度范数前因子",
      "en": "Gradient norm prefactors under variable step reuse",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "variable-reuse-spectral-gradient",
        "continuous-spectrum-sublinear-delay",
        "spectral-gradient-query-crossings"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 11,
      "archive": true
    },
    {
      "id": "projected-bb-two-update-stability",
      "zh": "投影 BB 的两步欧氏收缩与纯 BB2 扩张例",
      "en": "Finite-step stability of projected Barzilai–Borwein methods on convex cones",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "projected-bb-critical-cone",
        "projected-bb-sharp-two-step"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 9,
      "archive": true
    },
    {
      "id": "finite-seed-isospectral-query",
      "zh": "有限随机种子下的等谱矩阵查询",
      "en": "Isospectral matrix–vector queries with finite random seeds",
      "groupZh": "查询复杂度与谱方法",
      "groupEn": "Query complexity and spectral methods",
      "related": [
        "curvature-query-budget",
        "exact-isospectral-query-recovery"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 7,
      "archive": true
    },
    {
      "id": "variable-reuse-zero-critical",
      "zh": "变复用谱步长在零与临界指数之间的收敛",
      "en": "Spectral convergence under variable step reuse between zero and the critical exponent",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "variable-reuse-norm-prefactors",
        "variable-reuse-spectral-gradient",
        "continuous-spectrum-sublinear-delay"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 12,
      "archive": true
    },
    {
      "id": "projected-bb1-sharp-threshold",
      "zh": "投影 BB1 的两步锐阈值与三步收缩",
      "en": "Sharp two-update contraction and an explicit three-update bound for projected Barzilai–Borwein steps",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restart, projection and line search",
      "related": [
        "projected-bb-two-update-stability",
        "projected-bb-critical-cone",
        "projected-bb-sharp-two-step"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 10,
      "archive": true
    },
    {
      "id": "bb112-large-spectrum-support",
      "zh": "三步 BB112 的大谱宽支撑与锐渐近常数",
      "en": "Worst-case spectral support and the sharp large-condition limit for a BB112 prefix",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-three-step-endpoint-extremizers",
        "bb-arbitrary-spectrum-prefix",
        "two-step-bb-warm-ratios"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 6,
      "archive": true
    },
    {
      "id": "mixed-exponent-spectral-reuse",
      "zh": "含超临界指数的混合复用与端点平衡",
      "en": "Local convergence of mixed-exponent spectral reweighting",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "variable-reuse-zero-critical",
        "variable-reuse-norm-prefactors",
        "variable-reuse-spectral-gradient"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 6,
      "archive": true
    },
    {
      "id": "bb112-initialization-scale",
      "zh": "三步 BB112 的初始化尺度与锐渐近系数",
      "en": "The effect of the initial step on the worst-case three-step BB prefix",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb112-large-spectrum-support",
        "bb-three-step-endpoint-extremizers"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 7,
      "archive": true
    },
    {
      "id": "bb112-fixed-scale-certificates",
      "zh": "三步 BB112 的全局最优初始化尺度",
      "en": "The optimal fixed initialization scale for the three-step BB112 prefix",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb112-initialization-scale",
        "bb112-large-spectrum-support"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 7,
      "archive": true
    },
    {
      "id": "alternating-bb-six-phase-sharp-bound",
      "zh": "交替 Barzilai–Borwein 法的六相位上界与均分闭合",
      "en": "A six-phase bound and balanced closure for alternating Barzilai–Borwein",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "alternating-bb-four-phase-sharp-bound",
        "alternating-bb-fixed-score-potential"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 5,
      "archive": true
    },
    {
      "id": "bb1-three-spectrum-transverse-growth",
      "zh": "三谱匹配 BB1 端点轨道的横向增长",
      "en": "Transverse growth near matched endpoint orbits of three-spectrum BB1",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bb1-three-spectrum-root-superlinear"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.29",
      "pages": 4,
      "archive": true
    },
    {
      "id": "bb1-armijo-sharp-spectral-threshold",
      "zh": "BB1 单调回溯的尖锐谱比阈值",
      "en": "The sharp spectral-ratio threshold for monotone BB1 backtracking",
      "groupZh": "谱步长与 BB 方法",
      "groupEn": "Spectral steps and BB methods",
      "related": [
        "bb-armijo-attracting-cycle",
        "gll-bb1-persistent-backtracking"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.29",
      "pages": 8,
      "archive": true
    },
    {
      "id": "four-spectrum-minimum-random-branches",
      "zh": "四维等谱随机查询的最少路径数",
      "en": "The minimum random support for a four-dimensional isospectral query",
      "groupZh": "查询复杂度与谱方法",
      "groupEn": "Query complexity and spectral methods",
      "related": [
        "exact-isospectral-query-recovery",
        "finite-seed-isospectral-query"
      ],
      "version": "0.3",
      "releaseDate": "2026.11.30",
      "pages": 13,
      "archive": true
    },
    {
      "id": "seven-node-spectral-product-certificates",
      "zh": "两类七点谱的乘积极小极大值",
      "en": "Product minimax values on two seven-node spectra",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "ritz-minimal-face",
        "ritz-vanishing-spectral-support"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 4,
      "archive": true
    },
    {
      "id": "narrow-ritz-local-residence-ratio",
      "zh": "四点延迟 Ritz 的局部驻留首项与相邻概率比",
      "en": "Exact local residence asymptotics and probability ratios for four-node delayed Ritz sweeps",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "four-node-ritz-residence-law",
        "ritz-finite-width-residence",
        "narrow-ritz-slow-block"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 5,
      "archive": true
    },
    {
      "id": "narrow-ritz-sharp-three-sweep",
      "zh": "四点延迟 Ritz 的三扫锐常数与全局速率上界",
      "en": "Sharp three-sweep constants and a uniform rate bound for four-node delayed Ritz sweeps",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "narrow-ritz-slow-block",
        "ritz-vanishing-spectral-support",
        "narrow-ritz-local-residence-ratio"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 6,
      "archive": true
    },
    {
      "id": "narrow-ritz-six-sweep-bound",
      "zh": "四点延迟 Ritz 的三扫极值历史与六扫上界",
      "en": "Sharp three-sweep histories and a six-sweep upper bound for four-node delayed Ritz",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "narrow-ritz-sharp-three-sweep",
        "narrow-ritz-local-residence-ratio",
        "four-node-ritz-residence-law"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.30",
      "pages": 9,
      "archive": true
    },
    {
      "id": "noisy-warm-start-objective-drop",
      "zh": "两次含噪梯度观测下的暖启动降幅",
      "en": "Objective decrease in a warm start with two noisy gradient observations",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "accepted-chord-stopping-certificates",
        "curvature-query-budget",
        "noisy-missing-curvature"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.30",
      "pages": 5,
      "archive": true
    },
    {
      "id": "two-step-terminal-risk",
      "zh": "给定梯度历史的两步末步风险",
      "en": "Two-step terminal risk after a fixed gradient history",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "trial-firsthit",
        "accepted-chord-stopping-certificates",
        "certified-chord"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 6,
      "archive": true
    },
    {
      "id": "midpoint-stopping-information",
      "zh": "中点梯度阈值的有限查询判定",
      "en": "Finite-query decisions for a midpoint gradient threshold",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "accepted-chord-stopping-certificates",
        "midpoint-jet-recovery",
        "trial-firsthit"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 6,
      "archive": true
    },
    {
      "id": "midpoint-jet-recovery",
      "zh": "两端完整观测下的中点导数最优恢复",
      "en": "Optimal midpoint derivative recovery from two complete endpoint observations",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "midpoint-stopping-information",
        "certified-chord",
        "curvature-query-budget"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 3,
      "archive": true
    },
    {
      "id": "terminal-half-firsthit-cost",
      "zh": "终止半步的首次达标与查询次数",
      "en": "First hitting and query counts for terminal half-steps",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsizes and stopping criteria",
      "related": [
        "midpoint-stopping-information",
        "midpoint-jet-recovery",
        "trial-firsthit"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 5,
      "archive": true
    },
    {
      "id": "rejected-trial-curvature",
      "zh": "拒绝试探值的曲率信息与首停反例",
      "en": "Curvature from rejected trial values and a first-hitting counterexample",
      "groupZh": "曲率信息与步长",
      "groupEn": "Curvature information and stepsizes",
      "related": [
        "terminal-half-firsthit-cost",
        "midpoint-jet-recovery",
        "trial-firsthit"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.30",
      "pages": 8,
      "archive": true
    },
    {
      "id": "twin-gradient-firsthit",
      "zh": "双点梯度选择可能推迟首次达标",
      "en": "Choosing the smaller of two gradients can delay first attainment",
      "groupZh": "步长设计与停止条件",
      "groupEn": "Stepsize design and stopping rules",
      "related": [
        "terminal-half-firsthit-cost",
        "rejected-trial-curvature",
        "midpoint-jet-recovery"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 5,
      "archive": true
    },
    {
      "id": "projected-bb-short-cycles",
      "zh": "投影 BB 的短周期与共同 Hessian",
      "en": "Short cycles and a common Hessian for projected BB",
      "groupZh": "重启、投影与线搜索",
      "groupEn": "Restarts, projection, and line searches",
      "related": [
        "projected-bb-two-update-stability",
        "projected-bb1-sharp-threshold"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 6,
      "archive": true
    },
    {
      "id": "bb-fixed-spectrum-replay",
      "zh": "固定谱点上的延迟 BB 前缀重放",
      "en": "Exact replay of delayed BB prefixes on a fixed spectrum",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-arbitrary-spectrum-prefix",
        "bb112-large-spectrum-support",
        "two-step-bb-warm-ratios"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 6,
      "archive": true
    },
    {
      "id": "bb-moving-spectrum-dimension",
      "zh": "可移动谱上延迟 BB 前缀的维数判据",
      "en": "Minimal dimensions for delayed BB replay on a movable spectrum",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-fixed-spectrum-replay",
        "bb-arbitrary-spectrum-prefix",
        "bb112-large-spectrum-support"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 8,
      "archive": true
    },
    {
      "id": "bb-terminal-replay-dimension",
      "zh": "延迟 BB 前缀的末端量与最小谱维数",
      "en": "Minimal spectral dimensions for terminal observables of delayed BB",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-fixed-spectrum-replay",
        "bb-moving-spectrum-dimension",
        "two-step-bb-warm-ratios"
      ],
      "version": "0.1",
      "releaseDate": "2026.11.30",
      "pages": 7,
      "archive": true
    },
    {
      "id": "bb-terminal-spectral-moments",
      "zh": "延迟 BB 前缀的多阶末端谱矩重放",
      "en": "Exact replay of multiple terminal spectral moments in delayed BB",
      "groupZh": "谱梯度与周期切换",
      "groupEn": "Spectral gradients and periodic switching",
      "related": [
        "bb-terminal-replay-dimension",
        "bb-moving-spectrum-dimension",
        "bb-fixed-spectrum-replay"
      ],
      "version": "0.2",
      "releaseDate": "2026.11.30",
      "pages": 9,
      "archive": true
    },
    {
      "id": "ritz-compatible-stable-graph",
      "zh": "六周期调和 Ritz 返回的相容扰动与稳定流形",
      "en": "Compatible perturbations and the stable manifold of a six-sweep harmonic Ritz return",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "ritz-six-sweep-exit-time",
        "narrow-ritz-six-sweep-bound",
        "narrow-ritz-sharp-three-sweep",
        "four-sweep-ritz-energy-cycles"
      ],
      "version": "0.2",
      "releaseDate": "2026.12.10",
      "pages": 6,
      "archive": true
    },
    {
      "id": "ritz-six-sweep-exit-time",
      "zh": "四点调和 Ritz 六周期附近的停留时间",
      "en": "Residence time near a six-sweep harmonic Ritz cycle",
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "related": [
        "ritz-compatible-stable-graph",
        "narrow-ritz-local-residence-ratio"
      ],
      "version": "0.1",
      "releaseDate": "2026.12.10",
      "pages": 6,
      "archive": true
    },
    {
      "id": "ritz-random-angle-exit",
      "zh": "四点调和 Ritz 六周期的随机方向停留概率",
      "en": "Residence probabilities for random directions near a six-sweep harmonic Ritz cycle",
      "related": [
        "ritz-six-sweep-exit-time",
        "ritz-compatible-stable-graph"
      ],
      "pages": 8,
      "groupZh": "LMSD 与 Ritz 方法",
      "groupEn": "LMSD and Ritz methods",
      "version": "0.1",
      "releaseDate": "2026.12.10",
      "archive": true
    }
  ],
  "papers": [
    {
      "id": "2608.07839",
      "title": "The Sharp Worst-Case Asymptotic Rate of the Barzilai–Borwein Method in ℝ^d and Hilbert Spaces",
      "authors": "Shutai Yang, Ya-Xiang Yuan",
      "date": "2026-08",
      "venue": "arXiv preprint",
      "venueZh": "arXiv 预印本",
      "zh": "在有限维一致正定二次问题上，BB1 和 BB2 从任意正首步出发，梯度的渐近收敛因子至多为 (b₀−a₀)/(b₀+a₀)，其中 a₀ 和 b₀ 是初始梯度的谱支撑端点。谱有至少两个不同特征值时，匹配的首步和平衡的端点梯度轨迹达到最坏界。论文还研究 Hilbert 空间上有界自伴一致正定算子，以及驻点处梯度严格 Fréchet 可微且其导数自伴一致正定时的局部速率。",
      "en": "For a finite-dimensional uniformly positive quadratic, BB1 and BB2 with any positive first step have a gradient root factor at most (b₀−a₀)/(b₀+a₀), where a₀ and b₀ are the endpoints of the initial gradient’s spectral support. With at least two distinct eigenvalues, matched initialization and a balanced endpoint trajectory attain the worst-case bound. The paper also treats bounded self-adjoint uniformly positive operators on Hilbert space and local rates for a strictly Fréchet-differentiable gradient with a self-adjoint uniformly positive derivative at the stationary point.",
      "file": "assets/documents/arxiv-2608.07839v1.pdf",
      "fileLabelZh": "arXiv v1 PDF",
      "fileLabelEn": "arXiv v1 PDF",
      "manuscript": "assets/documents/research/bb-sharp-rate-author-manuscript.pdf",
      "manuscriptPages": 55
    },
    {
      "id": "2609.12084",
      "title": "Lyapunov Functions and R-Linear Convergence for Quadratic Barzilai-Borwein Dynamics",
      "authors": "Shutai Yang, Ya-xiang Yuan",
      "date": "2026-09",
      "venue": "Preprint",
      "venueZh": "预印本",
      "zh": "若初始活跃谱的两个端点在首步后仍有梯度分量，这两个分量范数的加权乘积可作为 Lyapunov 函数。论文求出端点单项式中唯一的极小极大指数，并据此证明有限维二次问题上 BB 法的 R 线性收敛。",
      "en": "If both endpoints of the initial active spectrum survive the first step, a weighted product of the two endpoint gradient norms is a Lyapunov function. The paper determines the unique minimax exponents among endpoint monomials and uses the resulting decay law to prove R-linear convergence for finite-dimensional quadratic problems.",
      "file": "assets/documents/arxiv-2609.12084v1.pdf",
      "fileLabelZh": "arXiv v1 PDF",
      "fileLabelEn": "arXiv v1 PDF"
    },
    {
      "id": "2609.12100",
      "title": "R-Linear Convergence of Barzilai-Borwein Methods on Strictly Convex Quadratics via Closed-Cone Homogeneous Dynamics",
      "authors": "Shutai Yang, Ya-xiang Yuan",
      "date": "2026-09",
      "venue": "arXiv preprint",
      "venueZh": "arXiv 预印本",
      "zh": "把相邻两步的梯度合成一个状态后，BB 法在相容状态的闭锥上成为连续的正齐次迭代。论文由逐轨道收敛推出有限步的一致收缩，并给出有限维严格凸二次问题上 BB1、BB2 及固定正谱权变体的 R 线性收敛界。",
      "en": "Writing consecutive gradients as one state makes the BB iteration continuous and positively homogeneous on the closed cone of compatible states. For finite-dimensional strictly convex quadratics, trajectory-wise convergence then yields uniform contraction over finitely many steps and an R-linear estimate for BB1, BB2, and fixed positive spectral weights.",
      "file": "assets/documents/arxiv-2609.12100v1.pdf",
      "fileLabelZh": "arXiv v1 PDF",
      "fileLabelEn": "arXiv v1 PDF",
      "manuscript": "assets/documents/research/bb-closed-cone-author-manuscript.pdf",
      "manuscriptPages": 11
    },
    {
      "id": "2609.12114",
      "title": "Global and Unconditional R-Linear Convergence of Rank-Compressed Weighted LMSD Sweeps for Strictly Convex Quadratics",
      "authors": "Shutai Yang, Ya-xiang Yuan",
      "date": "2026-09",
      "venue": "arXiv preprint",
      "venueZh": "arXiv 预印本",
      "zh": "在严格凸二次问题上，每轮先取梯度历史的列空间，再由其中的 Ritz 值确定下一轮步长。整轮的行列式公式给出精确秩压缩下的全局收敛。将相邻端点写成闭锥上的状态后，由紧性得到对相容初态一致的 R 线性界。结果涵盖固定正谱权和调和 Ritz 步长。",
      "en": "The method takes the column space of the gradient history and uses its Ritz values to set the stepsizes of the next sweep. For strictly convex quadratics, the determinant formula for a complete sweep gives global convergence with exact rank compression. A compactness argument on the closed cone of compatible endpoint pairs then gives a uniform R-linear estimate. The result includes fixed positive spectral weights and harmonic Ritz steps.",
      "file": "assets/documents/arxiv-2609.12114v1.pdf",
      "fileLabelZh": "arXiv v1 PDF",
      "fileLabelEn": "arXiv v1 PDF",
      "manuscript": "assets/documents/research/weighted-lmsd-author-manuscript.pdf",
      "manuscriptPages": 28
    }
  ],
  "articles": [
    {
      "title": "基于行列式乘子表示的 LMSD 收敛证明及加权 Ritz 推广",
      "meta": "杨书泰 ·《蛙鸣》第 68 期 · 2026.07 · pp. 33–50",
      "zh": "文章把一组迭代对梯度各谱分量的作用写成行列式之比，再用 Cauchy–Binet 公式展开。据此证明了有限记忆最速下降法（LMSD）、调和 LMSD 和一类固定正权重的 Ritz 方法在严格凸二次问题上全局收敛。",
      "en": "The article expresses the effect of a full sweep on each spectral component of the gradient as a ratio of determinants. A Cauchy–Binet expansion then gives global convergence on strictly convex quadratics for limited-memory steepest descent (LMSD), its harmonic variant, and a class of Ritz methods with fixed positive weights.",
      "file": "assets/documents/warming-68-yang-shutai.pdf"
    },
    {
      "title": "对《三体》中数学问题的一点探究（初二）",
      "meta": "杨书泰 ·《数理天地：初中版》· 2018 年第 5 期 · p. 47",
      "zh": "一篇初二时写的短文，讨论刘慈欣小说《三体》引出的数学问题。",
      "en": "A short essay written in eighth grade about mathematical questions inspired by Liu Cixin’s novel The Three-Body Problem.",
      "url": "https://www.zhangqiaokeyan.com/academic-journal-cn_mathematical-world-junior-high-school-edition_thesis/0201269840423.html"
    }
  ],
  "talks": [
    {
      "title": "谱梯度法的离散动力系统分析：收敛性、最坏收敛因子与 Lyapunov 函数",
      "meta": "2026.10 · 实用最优化算法 · 课程读书报告 · 37 页",
      "zh": "报告先推导 Barzilai 和 Borwein 1988 年论文中的二维递推，再说明 BB 和有限记忆最速下降法（LMSD）如何利用历史梯度，以及这类步长的收敛结果。",
      "en": "The reading report works through the two-dimensional recurrence in Barzilai and Borwein’s 1988 paper. It then traces how the use of past gradients shapes convergence analyses of BB and limited-memory steepest descent (LMSD).",
      "file": "assets/documents/research/spectral-gradient-reading-report.pdf"
    },
    {
      "title": "谱梯度法的离散动力系统分析：课程汇报",
      "meta": "2026.10 · 实用最优化算法 · 课程展示 · 42 页（含附录）",
      "zh": "配套幻灯片从一条梯度范数反弹的 BB 轨道讲起，展示历史梯度怎样决定步长，以及如何构造沿迭代单调的 Lyapunov 函数。末尾附证明细节和参考文献。",
      "en": "The companion slides open with a BB example in which the gradient norm can rise. They show how past gradients determine the step sizes and how to construct a Lyapunov function that is nonincreasing along the iterates. Proof details and references follow the main slides.",
      "file": "assets/documents/research/spectral-gradient-course-slides.pdf"
    },
    {
      "title": "数学与系统科学研究院开学典礼新生代表发言",
      "meta": "2026.09.29 · 新生代表 · 发言稿",
      "zh": "我回顾了初做优化研究时反复推敲证明的经历，也谈到在人工智能时代，数学训练怎样帮助我们提出问题、检验论证并保持独立思考。",
      "en": "In this opening ceremony speech, I reflect on starting out in optimization research and on how mathematical training helps us ask questions, check arguments, and think independently while using AI.",
      "file": "assets/documents/amss-2026-opening-speech.pdf",
      "url": "https://amss.cas.cn/ttxw/202609/t20260930_8288764.html"
    },
    {
      "title": "块映射视角下固定记忆谱梯度法的统一收敛理论及应用（本科毕业论文）",
      "meta": "2026.05 · 中国科学技术大学 · 本科毕业论文 · 119 页",
      "zh": "这篇本科论文把固定记忆谱梯度法的一组迭代写成一个映射，证明所研究的一类方法在严格凸二次问题上的收敛，并分析带非单调线搜索的非线性版本在何种条件下局部 R 线性收敛。附有数值实验和 MATLAB 代码。",
      "en": "The full thesis treats each sweep of a fixed-memory spectral gradient method as a single update. It proves convergence on strictly convex quadratics and studies when a nonlinear variant with a nonmonotone line search converges locally at an R-linear rate. Numerical experiments and MATLAB code are included.",
      "file": "assets/documents/undergraduate-thesis.pdf"
    },
    {
      "title": "块映射视角下固定记忆谱梯度法的统一收敛理论及应用（毕业设计答辩）",
      "meta": "2026.05 · 中国科学技术大学 · 毕业设计答辩 · 40 页",
      "zh": "本科毕设答辩用相邻两组迭代的起点梯度说明怎样分析固定记忆方法的收敛。一个二维算例展示了 BB1 在严格凸二次问题上怎样达到最坏的渐近收敛因子。",
      "en": "The thesis defense slides show how the gradients at the start of two successive sweeps are used to analyze convergence. A two-dimensional example shows how BB1 attains its worst-case asymptotic convergence factor on a strictly convex quadratic.",
      "file": "assets/documents/undergraduate-thesis-slides.pdf"
    },
    {
      "title": "加权 Ritz-sweep 谱梯度法的齐次块动力系统理论与收敛性分析（大创项目答辩）",
      "meta": "2026.05 · 国家级大创项目 · 答辩报告 · 40 页",
      "zh": "大创答辩用标准和调和 LMSD 说明加权 Ritz 步长的取法，并比较了不同权重和记忆长度在二次算例中的表现。",
      "en": "The project defense slides use standard and harmonic LMSD to illustrate how weighted Ritz steps are chosen, then compare weights and memory lengths on quadratic test problems.",
      "file": "assets/documents/innovation-project-slides.pdf"
    },
    {
      "title": "加权 Ritz-sweep 谱梯度法的齐次块动力系统理论与收敛性分析（大创项目研究报告）",
      "meta": "2026.05.14 · 大学生创新训练计划 · 研究报告 · 119 页",
      "zh": "报告说明如何用已有的梯度信息计算一组加权 Ritz 步长，给出严格凸二次问题上的收敛证明，并附实验和实现代码。原立项题为《强 Lyapunov 框架下优化算法的全局收敛性研究与应用》，见所附通知节选。",
      "en": "The full project report explains how past gradients determine weighted Ritz steps and gives convergence proofs for strictly convex quadratics, along with numerical experiments and implementation code. The attached approval notice records the original project title, “Global Convergence and Applications of Optimization Algorithms under a Strong Lyapunov Framework.”",
      "file": "assets/documents/weighted-ritz-sweep-research-report.pdf",
      "projectNotice": "assets/documents/research/ustc-national-innovation-project-approval-2025.pdf"
    },
    {
      "title": "最优化算法课程汇报：BB 方法的 R 线性收敛",
      "meta": "2026.05 · 中国科学技术大学本科课程 · 最优化算法 · 39 页",
      "zh": "讲解 Dai 和 Liao（2002）怎样证明 BB 方法在严格凸二次问题上 R 线性收敛，并用本科毕设的 LMSD 算例说明梯度范数起伏时怎样看出整体的几何衰减。",
      "en": "These slides explain Dai and Liao’s 2002 proof of R-linear convergence for BB on strictly convex quadratics. LMSD examples from the undergraduate thesis illustrate what a geometric decay envelope can look like when gradient norms fluctuate.",
      "file": "assets/documents/research/optimization-algorithms-course-presentation.pdf"
    }
  ],
  "manuscripts": [
    {
      "id": "bb-asymptotic",
      "zh": "BB 方法的最紧渐近速率",
      "en": "Sharp worst-case asymptotic rates for Barzilai–Borwein methods",
      "groupZh": "BB 谱步长",
      "groupEn": "Barzilai–Borwein steps",
      "pages": 38,
      "arxiv": "https://arxiv.org/abs/2608.07839",
      "formal": "bb-asymptotic"
    },
    {
      "id": "bb-uniform",
      "zh": "BB 方法的有限维临界一致率",
      "en": "A sharp uniform rate for Barzilai–Borwein methods",
      "groupZh": "BB 谱步长",
      "groupEn": "Barzilai–Borwein steps",
      "pages": 13,
      "formal": "bb-uniform",
      "guide": "bb-uniform-guide.pdf",
      "guideZh": "中文证明导读",
      "guideEn": "Proof guide in Chinese"
    },
    {
      "id": "lmsd-spectral",
      "zh": "固定权 LMSD 的谱界与再生",
      "en": "Sharp spectral bounds and regeneration in limited-memory steepest descent",
      "groupZh": "LMSD 与 Ritz 重用",
      "groupEn": "LMSD and Ritz reuse",
      "pages": 115
    },
    {
      "id": "lmsd-reuse",
      "zh": "历史谱梯度法的共同 Lyapunov 界与最优 Ritz 重用",
      "en": "Common Lyapunov bounds and optimal Ritz reuse in spectral gradient methods",
      "groupZh": "LMSD 与 Ritz 重用",
      "groupEn": "LMSD and Ritz reuse",
      "pages": 37
    }
  ]
};
