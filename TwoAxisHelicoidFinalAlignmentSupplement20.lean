import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.PaperNonflatDoubleAngularDefect
import TwoAxisHelicoid.PaperUnconditionalGaussCapPlanarity
import TwoAxisHelicoid.TwoAxisBranch2HalfspaceRigidity
import TwoAxisHelicoid.TwoAxisHalfTurnNormalCore

/-!
Supplement 20 to the final-paper alignment root:
- Zero-`TraceData` decoupling core (`PaperGeometricUnitNormalCore`), collapsing
  Track A2/B supplement import closures well below the Linux memory-map limit;
- Branch 1 & Track A2 double-leaf, halfspace, slab, half-turn normal, and
  angular-defect bridges (`PaperNonflatDoubleAngularDefect`,
  `TwoAxisBranch2HalfspaceRigidity`, `TwoAxisHalfTurnNormalCore`, and their
  zero-`TraceData` dependencies);
- Intrinsic smooth universal cover (`PaperSmoothUniversalCover`), oriented
  double cover (`PaperLeafOrientedDoubleCover`), Perron–Green parabolic/hyperbolic
  dichotomy (`PaperPerronGreenDichotomy`), hyperbolic pullback & uniformization
  (`PaperHyperbolicGreenPullback`, `PaperHyperbolicRiemannSurfaceUniformization`),
  and parabolic Liouville theory (`PaperParabolicLiouville`);
- Unconditional halfspace/origin-plane double-leaf barriers
  (`PaperUnconditionalHalfspaceDoubleLeafBarrier`) and unconditional
  Osserman/Bernstein Gauss-cap omission planarity
  (`PaperUnconditionalGaussCapPlanarity`).
-/
