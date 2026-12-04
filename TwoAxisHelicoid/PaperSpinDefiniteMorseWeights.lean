import TwoAxisHelicoid.PaperSpinMorseLevelCircleParameters
import TwoAxisHelicoid.PaperSpinMorseSaddleBlockWeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

structure SpinDefiniteCutData (f w:Y→ℝ) (h s a:ℝ) (c:PartialDiffeomorph Rp Rp Y ℂ ∞) where
  radius : ℝ
  disk : c.target=ball 0 radius
  room : 4*a<radius
  positive : 0<a
  sign : s*s=1
  smooth : ContMDiff Rp 𝓘(ℝ) ∞ w
  unit : ∀y,w y∈Icc 0 1
  norm_model : ∀y∈c.source,f y=h+s*‖c y‖^2
  plateau : ∀y∈c.source,‖c y‖≤a → w y=1
  exterior : ∀y∉c.source,w=ᶠ[𝓝 y] 0

theorem spinDefiniteCutWeight_exists {f:Y→ℝ} {h s a R:ℝ} (c:PartialDiffeomorph Rp Rp Y ℂ ∞)
    (disk:c.target=ball 0 R) (ap:0<a) (room:4*a<R) (ss:s*s=1) {p:Y} (ps:p∈c.source) (cz:c p=0)
    (model:∀y∈c.source,f y=h+s*‖c y‖^2) :
    ∃ (w:Y→ℝ) (_:SpinDefiniteCutData f w h s a c),w=ᶠ[𝓝 p] 1 := by
  obtain ⟨w,sm,unit,near,weight,out⟩:=spinMorseBlockWeight_extension c disk ap room ps cz
  refine ⟨w,⟨R,disk,room,ap,ss,sm,unit,model,?_,?_⟩,near⟩
  · intro y ys hh
    rw [weight y ys]
    exact spinMorseBlockWeight_one ap _ ((spinMorseCrossRadius_le_norm _).trans hh)
  · intro y ys
    have closed: IsClosed (spinMorseClosedSquare c (2*a)):=(spinMorseClosedSquare_compact c disk (by linarith : 2*(2*a)<R)).isClosed
    have off:y∉spinMorseClosedSquare c (2*a):=fun h=>ys ((spinMorseClosedSquare_iff c disk (by linarith : 2*(2*a)<R) y).mp h).1
    filter_upwards [closed.isOpen_compl.mem_nhds off] with u hu
    exact out u hu

variable {f w:Y→ℝ} {h s a:ℝ} {c:PartialDiffeomorph Rp Rp Y ℂ ∞} (K:SpinDefiniteCutData f w h s a c)

def spinDefiniteLevelShift (f w:Y→ℝ) (s:ℝ) (y:Y):=f y+s*w y

omit [T2Space Y] in
include K in
theorem SpinDefiniteCutData.shifted_zero (y:Y) :
    spinDefiniteLevelShift f w s y=h ↔ f y=h ∧ y∉c.source := by
  constructor
  · intro hy
    change f y+s*w y=h at hy
    by_cases ys:y∈c.source
    · rw [K.norm_model _ ys] at hy
      have pos:0<‖c y‖^2+w y:=by
        rcases eq_or_ne (c y) 0 with cz|nz
        · rw [K.plateau _ ys (by rw [cz,norm_zero];exact K.positive.le),cz,norm_zero]
          norm_num
        · linarith [sq_pos_of_pos (norm_pos_iff.mpr nz),(K.unit y).1]
      have non:s≠0:=by intro eq;have hh:=K.sign;rw [eq,zero_mul] at hh;exact zero_ne_one hh
      exact False.elim ((mul_ne_zero non pos.ne') (by linarith only [hy,show s*(‖c y‖^2+w y)=s*‖c y‖^2+s*w y by ring]))
    · exact ⟨by simpa only [(show w y=0 from (K.exterior _ ys).self_of_nhds),mul_zero,add_zero] using hy,ys⟩
  · rintro ⟨eq,ys⟩
    simp only [spinDefiniteLevelShift,(show w y=0 from (K.exterior _ ys).self_of_nhds),mul_zero,add_zero,eq]

omit [T2Space Y] in
include K in
theorem SpinDefiniteCutData.shifted_regular {p:Y} (pc:p∈c.source)
    (reg:∀y,f y=h → y≠p → spinSurfaceRegularAt f y) (y:Y) (eq:spinDefiniteLevelShift f w s y=h) :
    spinSurfaceRegularAt (spinDefiniteLevelShift f w s) y := by
  obtain ⟨fy,ys⟩:=(K.shifted_zero y).mp eq
  apply (spin_height_constant_germ_regular (f:=f) (d:=0) ?_).mpr (reg y fy (fun yp=>ys (yp ▸ pc)))
  filter_upwards [K.exterior _ ys] with u hu
  change f u+s*w u=f u+0
  rw [show w u=0 from hu,mul_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinDefiniteCutData.shifted_regular
