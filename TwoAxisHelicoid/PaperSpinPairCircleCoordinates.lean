import TwoAxisHelicoid.PaperSpinJoukowskiClosedPieces
import TwoAxisHelicoid.PaperSpinStandardCoreSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

theorem spinJoukowskiCap_on_punctured_disk {t:ℂ} (nt:t≠0):
    let a:=spinJoukowskiCapInverse t
    let u:=Complex.sqrt (1-(t/2)^2)
    a≠0 ∧ a+a⁻¹=4/t ∧ a⁻¹-a=4*u/t:=by
  let u:=Complex.sqrt (1-(t/2)^2)
  have us:u^2=1-(t/2)^2:=complex_sqrt_square _
  have den:(1:ℂ)+u≠0:=by
    intro bad
    have eq:u= -1:=by linear_combination bad
    rw [eq] at us
    have sq:t^2=0:=by linear_combination 4*us
    exact (pow_ne_zero 2 nt) sq
  have num:t/2≠0:=div_ne_zero nt (by norm_num)
  change (t/2)/(1+u)≠0 ∧ _ ∧ _
  refine ⟨div_ne_zero num den,?_,?_⟩
  · change (t/2)/(1+u)+((t/2)/(1+u))⁻¹=4/t
    field_simp
    linear_combination 4*us
  · change ((t/2)/(1+u))⁻¹-(t/2)/(1+u)=4*u/t
    field_simp
    linear_combination -4*us

theorem spinPairCapRoot_base (j:ℕ) {t:ℂ} (nt:t≠0):
    let a:=spinJoukowskiCapInverse t
    let x:=t⁻¹+spinBranchPairCenter j
    spinJoukowskiBase j a=x ∧ spinJoukowskiBase j a⁻¹=x ∧
      spinJoukowskiRoot a= -spinBranchPairRoot j x ∧ spinJoukowskiRoot a⁻¹=spinBranchPairRoot j x:=by
  let a:=spinJoukowskiCapInverse t
  let c:=spinBranchPairCenter j
  let x:=t⁻¹+c
  let u:=Complex.sqrt (1-(t/2)^2)
  obtain ⟨_,plus,minus⟩:=spinJoukowskiCap_on_punctured_disk nt
  change a⁻¹-a=4*u/t at minus
  have root:spinBranchPairRoot j x=t⁻¹*u:=by
    change (t⁻¹+c-c)*Complex.sqrt (1-((1/2:ℂ)/(t⁻¹+c-c))^2)=_
    rw [add_sub_cancel_right]
    have eq:(1/2:ℂ)/t⁻¹=t/2:=by rw [div_inv_eq_mul];ring
    rw [eq]
  have base:spinJoukowskiBase j a=x:=by
    change c+(a+a⁻¹)/4=t⁻¹+c
    rw [show a+a⁻¹=4/t from plus];ring
  refine ⟨base,?_,?_,?_⟩
  · change c+(a⁻¹+(a⁻¹)⁻¹)/4=x
    rw [inv_inv,add_comm a⁻¹];exact base
  · change (a-a⁻¹)/4= -spinBranchPairRoot j x
    rw [root]
    linear_combination -minus/4
  · change (a⁻¹-(a⁻¹)⁻¹)/4=spinBranchPairRoot j x
    rw [inv_inv,root]
    linear_combination minus/4

theorem spinCoreUnit_factor_at_pair (g:ℕ) (j:Fin g) (x:ℂ):spinCoreUnit g (Finset.range g) x=
    spinCoreUnit g ((Finset.range g).erase j) x*spinBranchPairRoot j x:=by
  have product:=Finset.prod_erase_mul (Finset.range g) (fun k=>spinBranchPairRoot k x) (Finset.mem_range.mpr j.isLt)
  dsimp [spinCoreUnit,spinPairedUnit]
  rw [←product]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPairCapRoot_base
#print axioms TwoAxisHelicoid.Paper.spinCoreUnit_factor_at_pair
