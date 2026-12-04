import TwoAxisHelicoid.PaperSpinSimultaneousHoleTrimming
import TwoAxisHelicoid.PaperSpinPhysicalTreeContraction
import TwoAxisHelicoid.PaperSpinFreeSeamRepresentatives

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
variable {Y V:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {J:V→Type} (A:SpinSphericalCutAssembly Y V J)
namespace SpinSphericalCutAssembly

def severedEnds (U:Set (Σv:V,J v)) (v:V):Set (J v):={i | (⟨v,i⟩:Σv:V,J v)∉U ∧ spinOrbitHead A.pairing ⟨v,i⟩=⟨v,i⟩}
def severedBlock (U:Set (Σv:V,J v)) (v:V):SpinHoledSphere (J v):=(A.block v).trimSet (A.severedEnds U v)
def trunkPart (U:Set (Σv:V,J v)) (v:V):Set Y:=spinSphericalPiece (A.severedBlock U v) (A.chart v)
def trunkRim (U:Set (Σv:V,J v)) (p:Σv:V,J v):Set Y:=spinSphericalPort (A.severedBlock U p.1) (A.chart p.1) p.2

theorem trunkPart_subset (U:Set (Σv:V,J v)) (v:V):A.trunkPart U v⊆A.pieces v:=image_mono ((A.block v).trimSet_core_subset _)

theorem trunkRim_original {U:Set (Σv:V,J v)} (p:Σv:V,J v) (no:p.2∉A.severedEnds U p.1):A.trunkRim U p=A.port p:=
  congrArg (fun s=>(A.chart p.1).symm '' s) ((A.block p.1).trimSet_other_circle _ no)

theorem severedPart_disjoint {U:Set (Σv:V,J v)} (p:Σv:V,J v) (cut:p.2∈A.severedEnds U p.1):Disjoint (A.port p) (A.trunkPart U p.1):=by
  apply disjoint_left.mpr
  rintro y ⟨z,zc,rfl⟩ ⟨t,tc,eq⟩
  have zt:t=z:=(A.chart p.1).symm.toOpenPartialHomeomorph.injOn (A.target _ ((A.block _).trimSet_core_subset _ tc))
    (A.target _ ((A.block _).circle_inside _ zc)) eq
  exact disjoint_left.mp ((A.block p.1).trimSet_old_circle_disjoint (A.severedEnds U p.1) cut) zc (zt ▸ tc)

theorem no_severed_edge {U:Set (Σv:V,J v)} (symm:∀p∈U,A.pairing p∈U) (p:Σv:V,J v) (outside:p∉U):
    p.2∈A.severedEnds U p.1 ∨ (A.pairing p).2∈A.severedEnds U (A.pairing p).1:=by
  rcases spinOrbitHead_eq_or A.pairing p with left|right
  · exact Or.inl ⟨outside,left⟩
  · exact Or.inr ⟨fun h=>outside (A.twice p ▸ symm _ h),(spinOrbitHead_flip A.pairing A.twice p).trans right⟩

theorem sigmaOwnerEquiv (v:V):∃e:J v≃↥(spinTreeVertexPort (Sigma.fst: (Σw:V,J w)→V) v),∀i,(e i).1=⟨v,i⟩:=by
  let f:J v→↥(spinTreeVertexPort (Sigma.fst:(Σw:V,J w)→V) v):=fun i=>⟨⟨v,i⟩,rfl⟩
  have inj:Injective f:=by intro i j e;exact (Sigma.mk.inj_iff.mp (congrArg Subtype.val e)).2.eq
  have sur:Surjective f:=by
    rintro ⟨⟨w,i⟩,eq⟩
    change w=v at eq;subst w;exact ⟨i,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _=>rfl⟩

def severedTreeAtlas {U:Set (Σv:V,J v)} (symm:∀p∈U,A.pairing p∈U):SpinPhysicalTreeAtlas Y V (Σv:V,J v) Sigma.fst A.pairing U where
  part:=A.trunkPart U
  rim:=A.trunkRim U
  block v:=by
    apply Nonempty.some
    obtain ⟨e,ev⟩:=sigmaOwnerEquiv (J:=J) v
    apply spin_mark_physical_block (A.severedBlock U v) (A.chart v) ((A.block v).trimSet_core_subset _ |>.trans (A.target v)) e rfl
    intro i;rw [ev];rfl
  same p chosen:=by
    rw [A.trunkRim_original p (fun h=>h.1 chosen),A.trunkRim_original (A.pairing p) (fun h=>h.1 (symm p chosen))]
    exact (A.circles p).symm
  intersect v w ne y hv hw:=by
    obtain ⟨i,iw,yi⟩:=A.overlap v w ne y (A.trunkPart_subset U v hv) (A.trunkPart_subset U w hw)
    let p:Σv:V,J v:=⟨v,i⟩
    have neCut:p∈U:=by
      by_contra no
      rcases A.no_severed_edge symm p no with a|b
      · exact disjoint_left.mp (A.severedPart_disjoint p a) yi hv
      · have cs:A.port p=A.port (A.pairing p):=A.circles p
        have hit:y∈A.port (A.pairing p):=cs ▸ yi
        exact disjoint_left.mp (A.severedPart_disjoint (A.pairing p) b) hit (iw.symm ▸ hw)
    exact ⟨p,neCut,rfl,iw,(A.trunkRim_original p (fun h=>h.1 neCut)).symm ▸ yi⟩

theorem one_sphere_after_severing [T2Space Y] {U:Set (Σv:V,J v)} (tree:SpinPortGrowth Sigma.fst A.pairing univ U):
    Nonempty (SpinMarkedPhysicalBlock Uᶜ ((A.severedTreeAtlas (tree.closed_partner A.twice)).body univ) (A.trunkRim U)):=
  (A.severedTreeAtlas (tree.closed_partner A.twice)).contract_tree A.twice tree
end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.one_sphere_after_severing
