import TwoAxisHelicoid.PaperMultiplicativeLeafDiskLifts
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.LocallyFinite

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Continuous interpolation of a family of matching unit time strips
on the whole closed half-line, jointly in all transverse parameters. -/
theorem glue_continuous_halfline_strips {V M:Type*}[TopologicalSpace V][TopologicalSpace M]
    (γ:ℕ→C(unitInterval×V,M))(seam:∀(n:ℕ)(v:V),γ n (1,v)=γ (n+1) (0,v)):
    ∃F:C(Ici (0:ℝ)×V,M),∀(n:ℕ)(t:unitInterval)(v:V),
      F (⟨(n:ℝ)+(t:ℝ),add_nonneg n.cast_nonneg t.2.1⟩,v)=γ n (t,v):=by
  let D:=Ici (0:ℝ)×V
  let time:D→ℝ:=fun z=>z.1.1
  have ct:Continuous time:=continuous_subtype_val.comp continuous_fst
  let j(n:ℕ)(z:D):unitInterval:=projIcc (0:ℝ) 1 zero_le_one (time z-n)
  have cj(n:ℕ):Continuous (j n):=continuous_projIcc.comp (ct.sub continuous_const)
  let B(n:ℕ):Set D:=time ⁻¹' Icc (n:ℝ) ((n:ℝ)+1)
  have closed(n:ℕ):IsClosed (B n):=isClosed_Icc.preimage ct
  have finite:LocallyFinite B:=by
    intro z
    obtain ⟨N,hN⟩:=exists_nat_gt (time z)
    refine ⟨{w:D|time w<N},(isOpen_lt ct continuous_const).mem_nhds hN,(finite_lt_nat N).subset ?_⟩
    rintro k ⟨w,hw,h'⟩
    have e:(k:ℝ)≤time w:=hw.1
    exact_mod_cast (e.trans_lt h')
  have covers:⋃n,B n=univ:=by
    apply eq_univ_of_forall
    intro z
    exact mem_iUnion.mpr ⟨⌊time z⌋₊,Nat.floor_le z.1.2,(Nat.lt_floor_add_one (time z)).le⟩
  let F(z:D):M:=γ ⌊time z⌋₊ (j ⌊time z⌋₊ z,z.2)
  have agrees(n:ℕ)(z:D)(hz:z∈B n):F z=γ n (j n z,z.2):=by
    rcases lt_or_eq_of_le hz.2 with short|endpt
    · have fl:⌊time z⌋₊=n:=(Nat.floor_eq_iff z.1.2).mpr ⟨hz.1,short⟩
      simp only [F,fl]
    · have e:time z=((n+1:ℕ):ℝ):=by simpa only [Nat.cast_add,Nat.cast_one] using endpt
      have fl:⌊time z⌋₊=n+1:=by rw [e,Nat.floor_natCast]
      have j0:j (n+1) z=0:=by simp [j,e]
      have j1:j n z=1:=by simp [j,endpt]
      simpa only [F,fl,j0,j1] using (seam n z.2).symm
  have cf:Continuous F:=finite.continuous covers closed (fun n=>
    (((γ n).continuous.comp ((cj n).prodMk continuous_snd)).continuousOn.congr (fun z hz=>agrees n z hz)))
  refine ⟨⟨F,cf⟩,?_⟩
  intro n t v
  let z:D:=(⟨(n:ℝ)+(t:ℝ),add_nonneg n.cast_nonneg t.2.1⟩,v)
  have tz:time z=n+(t:ℝ):=rfl
  have bz:z∈B n:=⟨by rw [tz];linarith [t.2.1],by rw [tz];linarith [t.2.2]⟩
  have jt:j n z=t:=by dsimp [j];rw [tz,add_sub_cancel_left];exact projIcc_of_mem zero_le_one t.2
  change F z=γ n (t,v)
  rw [agrees n z bz,jt]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.glue_continuous_halfline_strips
