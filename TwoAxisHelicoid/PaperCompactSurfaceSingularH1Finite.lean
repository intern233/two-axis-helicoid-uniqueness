import TwoAxisHelicoid.PaperEmbeddedDiskSpinRepresentative
import TwoAxisHelicoid.PaperGeometricTangentRescaling
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.FieldTheory.Finiteness
import TwoAxisHelicoid.PaperFiniteQuadraticGaussSum

/-! Genuine mod-two singular first homology of a compact connected Riemann surface is a
finite set. The proof uses a finite net, small paths in chart disks, and relative path
homotopies, without a genus assumption, homology presentation, or triangulation axiom. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric CategoryTheory
open scoped Topology Manifold
open scoped BigOperators
set_option maxHeartbeats 1700000

private theorem disk_paths_homotopic_in_surface {X : Type} [TopologicalSpace X]
    {U : Set X} (disk : Nonempty (U ≃ₜ ℂ)) {a b : X} (p q : Path a b)
    (mp : range p⊆U) (mq : range q⊆U) : p.Homotopic q := by
  let _ : ContractibleSpace U := disk.some.contractibleSpace
  let lift (v : Path a b) (hv : range v⊆U) : Path (⟨a,mp ⟨0,p.source⟩⟩:U) ⟨b,mp ⟨1,p.target⟩⟩ :=
    ⟨⟨fun t=>⟨v t,hv ⟨t,rfl⟩⟩,v.continuous.subtype_mk _⟩,Subtype.ext v.source,Subtype.ext v.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift p mp) (lift q mq)).map (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))

private theorem compact_surface_uniform_path_radius {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    (ε : ℝ) (ep : 0<ε) : ∃ r>0,∀ x y : X,dist y x<r → ∃ p : Path x y,∀ t,dist (p t) x<ε := by
  have choice (x : X) : ∃ P : TopologicalSpace.Opens X,x∈P ∧ (P:Set X)⊆ball x (ε/3) ∧ Nonempty (P ≃ₜ ℂ) :=
    surface_disk_neighborhood (⟨ball x (ε/3),isOpen_ball⟩ : TopologicalSpace.Opens X) x (mem_ball_self (by positivity))
  choose P mem sub homeo using choice
  obtain ⟨r,rp,cover⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun i=>(P i).isOpen)
    (fun x _=>mem_iUnion.mpr ⟨x,mem x⟩)
  refine ⟨r,rp,?_⟩
  intro x y h
  obtain ⟨i,near⟩ := cover x (mem_univ _)
  have ix : x∈P i := near (mem_ball_self rp)
  have iy : y∈P i := near h
  let _ : ContractibleSpace (P i) := (homeo i).some.contractibleSpace
  let path := PathConnectedSpace.somePath (⟨x,ix⟩ : P i) ⟨y,iy⟩
  let p : Path x y := path.map continuous_subtype_val
  refine ⟨p,?_⟩
  intro t
  have a : dist (p t) i<ε/3 := sub i (path t).2
  have b : dist x i<ε/3 := sub i ix
  linarith [dist_triangle_right (p t) x i]

private theorem compact_surface_uniform_homotopy_radius {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace ℂ X] :
    ∃ δ>0,∀ x : X,∀ {a b : X} (p q : Path a b),
      range p⊆ball x δ → range q⊆ball x δ → p.Homotopic q := by
  have choice (x : X) := surface_disk_neighborhood (⊤ : TopologicalSpace.Opens X) x (by trivial)
  choose V mem incl homeo using choice
  obtain ⟨δ,dp,cover⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun i=>(V i).isOpen)
    (fun x _=>mem_iUnion.mpr ⟨x,mem x⟩)
  refine ⟨δ,dp,?_⟩
  intro x a b p q hp hq
  obtain ⟨i,inc⟩ := cover x (mem_univ _)
  exact disk_paths_homotopic_in_surface (homeo i) p q (hp.trans inc) (hq.trans inc)

private theorem compact_metric_surface_H1_finite {X : Type} [MetricSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [PathConnectedSpace X] : Finite (geometricSingularH1 X) := by
  classical
  obtain ⟨δ,dp,smallHom⟩ := compact_surface_uniform_homotopy_radius (X:=X)
  obtain ⟨l₀,lp,smallPath⟩ := compact_surface_uniform_path_radius (X:=X) (δ/8) (by positivity)
  let h := min (l₀/8) (δ/16)
  have hp : 0<h := lt_min (by positivity) (by positivity)
  have hl : h≤l₀/8 := min_le_left _ _
  have hd : h≤δ/16 := min_le_right _ _
  obtain ⟨k,covers⟩ := isCompact_univ.elim_finite_subcover (fun i : X=>ball i h) (fun _=>isOpen_ball)
    (fun x _=>mem_iUnion.mpr ⟨x,mem_ball_self hp⟩)
  have near (x : X) : ∃ i : k,dist (i:X) x<h := by
    obtain ⟨i,ik,dist'⟩ := mem_iUnion₂.mp (covers (mem_univ x))
    exact ⟨⟨i,ik⟩,by simpa only [mem_ball,dist_comm] using dist'⟩
  choose vertex vertexDist using near
  have short (x : X) := smallPath x (vertex x) (by linarith [vertexDist x] : dist ((vertex x):X) x<l₀)
  choose connector connectorIn using short
  have graph (i j : k) : ∃ p : Path (i:X) (j:X),dist (j:X) i<l₀ → ∀ t,dist (p t) i<δ/8 := by
    by_cases n : dist (j:X) i<l₀
    · obtain ⟨e,he⟩ := smallPath i j n
      exact ⟨e,fun _=>he⟩
    · exact ⟨PathConnectedSpace.somePath _ _,fun h=>False.elim (n h)⟩
  choose edge edgeIn using graph
  let gen (ij : k×k) := generalPathEdgeClass (edge ij.1 ij.2)
  let W := Submodule.span (ZMod 2) (range gen)
  let γ := fun x=>generalPathEdgeClass (connector x)
  have stepMem {x y : X} (p : Path x y) (a : X) (inB : ∀ t,p t∈ball a h) :
      generalPathEdgeClass p-γ x+γ y∈W := by
    have xa : dist x a<h := by simpa only [mem_ball,p.source] using inB 0
    have ya : dist y a<h := by simpa only [mem_ball,p.target] using inB 1
    have yx : dist y x<2*h := by linarith [dist_triangle_right y x a]
    have close : dist ((vertex y):X) (vertex x)<l₀ := by
      linarith [vertexDist x,vertexDist y,dist_triangle ((vertex y):X) y (vertex x),dist_triangle_right y ((vertex x):X) x]
    let detour := ((connector x).trans (edge (vertex x) (vertex y))).trans (connector y).symm
    have pin : range p⊆ball x δ := by
      rintro _ ⟨t,rfl⟩
      have near_t : dist (p t) a<h := inB t
      change dist (p t) x<δ
      linarith [dist_triangle_right (p t) x a]
    have cin : range (connector x)⊆ball x δ := by
      rintro _ ⟨t,rfl⟩;change dist _ x<δ;linarith [connectorIn x t]
    have ein : range (edge (vertex x) (vertex y))⊆ball x δ := by
      rintro _ ⟨t,rfl⟩
      change dist _ x<δ
      linarith [edgeIn _ _ close t,vertexDist x,dist_triangle (edge (vertex x) (vertex y) t) ((vertex x):X) x]
    have yin : range (connector y)⊆ball x δ := by
      rintro _ ⟨t,rfl⟩;change dist _ x<δ
      linarith [connectorIn y t,dist_triangle (connector y t) y x]
    have din : range detour⊆ball x δ := by
      simp only [detour,Path.trans_range,Path.symm_range]
      exact union_subset (union_subset cin ein) yin
    have eq := generalPathEdgeClass_homotopic (smallHom x p detour pin din)
    simp only [detour,generalPathEdgeClass_trans,generalPathEdgeClass_symm] at eq
    have mh : gen (vertex x,vertex y)∈W := Submodule.subset_span ⟨_,rfl⟩
    convert mh using 1
    change generalPathEdgeClass p-γ x+γ y=generalPathEdgeClass (edge (vertex x) (vertex y))
    rw [eq];dsimp [γ];abel
  have loops {b : X} (p : Path b b) : generalPathEdgeClass p∈W := by
    obtain ⟨m,mz,mon,⟨N,Nend⟩,refineCover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x : X=>(isOpen_ball (x:=x) (ε:=h)).preimage p.continuous) (fun t _=>mem_iUnion.mpr ⟨p t,mem_ball_self hp⟩)
    have ind (j : ℕ) : generalPathEdgeClass (p.subpath (m 0) (m j))-γ (p (m 0))+γ (p (m j))∈W := by
      induction j with
      | zero => simpa only [Path.subpath_self,generalPathEdgeClass_refl,zero_sub,neg_add_cancel] using W.zero_mem
      | succ j ih =>
        obtain ⟨a,contained⟩ := refineCover j
        let q := p.subpath (m j) (m (j+1))
        have ins (t : unitInterval) : q t∈ball a h := by
          have mem : q t∈range q := mem_range_self t
          rw [show range q=p '' Icc (m j) (m (j+1)) from p.range_subpath_of_le _ _ (mon (Nat.le_succ j))] at mem
          obtain ⟨v,hv,ev⟩ := mem
          exact ev ▸ contained hv
        have plus := W.add_mem ih (stepMem q a ins)
        have e := generalPathEdgeClass_homotopic (Path.Homotopic.subpath_trans_subpath p (m 0) (m j) (m (j+1)))
        rw [generalPathEdgeClass_trans] at e
        rw [←e]
        convert plus using 1; abel
    have last := ind N
    rw [mz,Nend N le_rfl] at last
    have gc : γ (p 0)=γ (p 1) := congrArg γ (p.source.trans p.target.symm)
    rw [gc,sub_add_cancel] at last
    have eq : generalPathEdgeClass (p.subpath 0 1)=generalPathEdgeClass p :=
      generalPathEdgeClass_congr_points (fun t=>by rw [Path.subpath_zero_one];rfl)
    rwa [eq] at last
  let ι := (geometricSingularComplex X).homologyι 1
  let root := Classical.choice (inferInstance : Nonempty X)
  have im (c : geometricSingularH1 X) : ι c∈W := by
    obtain ⟨p,hp⟩ := geometricSingularH1_representedByLoop root c
    rw [←hp];change (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass p)∈W
    rw [generalLoopClass_opcycles]
    exact loops p
  let _ : Module.Finite (ZMod 2) W := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range gen)
  let _ : Finite W := Module.finite_of_finite (ZMod 2)
  apply Finite.of_injective (fun c : geometricSingularH1 X=>(⟨ι c,im c⟩:W))
  intro c d eq
  exact (ModuleCat.mono_iff_injective ι).mp inferInstance (congrArg Subtype.val eq)

/-- The cardinal in the manuscript's true Arf Gauss sum is a positive finite cardinal
for every compact connected Riemann surface, using its original singular H₁. -/
theorem compact_riemann_surface_singular_H1_finite {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X] : Finite (geometricSingularH1 X) := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace 𝓘(ℝ,ℂ) X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact compact_metric_surface_H1_finite

theorem compact_riemann_surface_singular_H1_card_pos {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X] : 0<Nat.card (geometricSingularH1 X) := by
  have _ := compact_riemann_surface_singular_H1_finite (X:=X)
  exact Nat.card_pos

theorem compact_riemann_surface_singular_H1_card_eq_two_pow {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X] :
    Nat.card (geometricSingularH1 X)=2^Module.finrank (ZMod 2) (geometricSingularH1 X) := by
  have _ := compact_riemann_surface_singular_H1_finite (X:=X)
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod]

/-- Definition 8.1(5)'s literal real sum for a function on the actual singular homology. -/
def compactSingularH1NormalizedGaussSum {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X] (q : geometricSingularH1 X→ZMod 2) : ℝ := by
  classical
  haveI := compact_riemann_surface_singular_H1_finite (X:=X)
  letI : Fintype (geometricSingularH1 X) := Fintype.ofFinite _
  exact (Real.sqrt (Fintype.card (geometricSingularH1 X)))⁻¹ * (∑ c,(-1:ℝ)^(q c).val)

theorem compactSingularH1NormalizedGaussSum_is_sign {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X]
    (q : geometricSingularH1 X→ZMod 2) (B : geometricSingularH1 X→+geometricSingularH1 X→+ZMod 2)
    (q0 : q 0=0) (polar : ∀ x y,q (x+y)=q x+q y+B x y)
    (nondegenerate : ∀ x,x≠0→B x≠0) :
    compactSingularH1NormalizedGaussSum q=1 ∨ compactSingularH1NormalizedGaussSum q= -1 := by
  classical
  have _ := compact_riemann_surface_singular_H1_finite (X:=X)
  let _ : Fintype (geometricSingularH1 X) := Fintype.ofFinite _
  exact finite_quadratic_normalized_gauss_sum_sign q B q0 polar nondegenerate

end TwoAxisHelicoid.Paper
