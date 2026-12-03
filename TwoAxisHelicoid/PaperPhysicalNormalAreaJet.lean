import TwoAxisHelicoid.NormalGraphMinimalEquation
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology
open scoped Topology ContDiff

abbrev PhysicalNormalHeightJet:=ℝ×(ℂ→L[ℝ]ℝ)

def physicalNormalGraphGram (g b c:ℝ) (p:PhysicalNormalHeightJet):ℝ:=
  normalGraphE g b c p.1 (p.2 1) (p.2 I)*normalGraphG g b c p.1 (p.2 1) (p.2 I)-
    normalGraphF g b c p.1 (p.2 1) (p.2 I)^2

def physicalNormalGraphArea (g b c:ℝ) (p:PhysicalNormalHeightJet):ℝ:=
  Real.sqrt (physicalNormalGraphGram g b c p)

theorem physicalNormalGraphArea_smoothAt (g b c:ℝ) {p:PhysicalNormalHeightJet}
    (reg:0<physicalNormalGraphGram g b c p):ContDiffAt ℝ ∞ (physicalNormalGraphArea g b c) p := by
  apply ContDiffAt.sqrt _ reg.ne'
  unfold physicalNormalGraphGram normalGraphE normalGraphF normalGraphG
  fun_prop

private theorem along_graph_gram {g b c h x y H X Y:ℝ} :
    HasDerivAt (fun t:ℝ=>normalGraphE g b c (h+t*H) (x+t*X) (y+t*Y)*
      normalGraphG g b c (h+t*H) (x+t*X) (y+t*Y)-normalGraphF g b c (h+t*H) (x+t*X) (y+t*Y)^2)
    (2*(((-b+h*((b^2+c^2)/g))*H+x*X)*normalGraphG g b c h x y+
      ((b+h*((b^2+c^2)/g))*H+y*Y)*normalGraphE g b c h x y-
      (-2*c*H+X*y+x*Y)*normalGraphF g b c h x y)) 0 := by
  have du:HasDerivAt (fun t:ℝ=>h+t*H) H 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const H).const_add h
  have dx:HasDerivAt (fun t:ℝ=>x+t*X) X 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const X).const_add x
  have dy:HasDerivAt (fun t:ℝ=>y+t*Y) Y 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const Y).const_add y
  let k:=(b^2+c^2)/g
  have e:=((((hasDerivAt_const (0:ℝ) g).sub ((du.const_mul 2).mul_const b)).add ((du.pow 2).mul_const k)).add (dx.pow 2))
  have f:=((du.const_mul (-2)).mul_const c).add (dx.mul dy)
  have G:=((((hasDerivAt_const (0:ℝ) g).add ((du.const_mul 2).mul_const b)).add ((du.pow 2).mul_const k)).add (dy.pow 2))
  convert (e.mul G).sub (f.pow 2) using 1 <;> try rfl
  simp [normalGraphE,normalGraphG,normalGraphF,k]
  ring

/-- The jet derivative of the physical area integrand evaluated on an
arbitrary variation is the same flux and source that occur in the weak
minimal-surface equation. -/
theorem physical_normal_graph_area_first_variation (g b c:ℝ) (p v:PhysicalNormalHeightJet)
    (reg:0<physicalNormalGraphGram g b c p) :
    fderiv ℝ (physicalNormalGraphArea g b c) p v =
      v.2 1*normalGraphFluxX g b c p.1 (p.2 1) (p.2 I)+
      v.2 I*normalGraphFluxY g b c p.1 (p.2 1) (p.2 I)+
      v.1*normalGraphSource g b c p.1 (p.2 1) (p.2 I) := by
  have along:HasDerivAt (fun t:ℝ=>p+t • v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have fd:=((physicalNormalGraphArea_smoothAt g b c reg).differentiableAt (by simp)).hasFDerivAt
  have fd0:HasFDerivAt (physicalNormalGraphArea g b c) (fderiv ℝ (physicalNormalGraphArea g b c) p) (p+(0:ℝ) • v):=by simpa using fd
  have raw:=fd0.comp_hasDerivAt 0 along
  have dg:=along_graph_gram (g:=g) (b:=b) (c:=c) (h:=p.1) (x:=p.2 1) (y:=p.2 I)
    (H:=v.1) (X:=v.2 1) (Y:=v.2 I)
  have nn:0<normalGraphE g b c (p.1+0*v.1) (p.2 1+0*v.2 1) (p.2 I+0*v.2 I)*
      normalGraphG g b c (p.1+0*v.1) (p.2 1+0*v.2 1) (p.2 I+0*v.2 I)-
      normalGraphF g b c (p.1+0*v.1) (p.2 1+0*v.2 1) (p.2 I+0*v.2 I)^2 := by simpa [physicalNormalGraphGram] using reg
  have explicit:=dg.sqrt nn.ne'
  have same : HasDerivAt (fun t:ℝ=>physicalNormalGraphArea g b c (p+t • v))
      (fderiv ℝ (physicalNormalGraphArea g b c) p v) 0 := by simpa [Function.comp_def] using raw
  have d:=same.unique (by simpa [physicalNormalGraphArea,physicalNormalGraphGram,smul_eq_mul] using explicit)
  rw [d]
  simp only [normalGraphFluxX,normalGraphFluxY,normalGraphSource,normalGraphArea]
  ring

end TwoAxisHelicoid.Paper
