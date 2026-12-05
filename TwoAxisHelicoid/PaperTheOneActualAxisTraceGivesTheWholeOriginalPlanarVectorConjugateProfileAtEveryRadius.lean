import TwoAxisHelicoid.PaperAllOriginalVectorConjugateBlowdownsHaveTheExactOrientedPhysicalQuarterTurnProfile
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- A single material curve on the actual spatial axis, independent of
scale or subsequence, models all three conjugate coordinates over the
whole original end. The error is uniformly sublinear. -/
theorem the_complete_original_end_conjugate_is_its_actual_axis_trace_minus_the_signed_planar_quarter_turn_up_to_sublinear_error
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)

    (rc:Continuous (coordinateToEuclidean ∘ R))(unitR:∀p,‖coordinateToEuclidean (R p)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∃γ:ℝ→s.carrier,Continuous γ ∧ (∀t,X (γ t)=t • m) ∧
      ∃B>0,∃Γ:ℝ→E3,(∀t,B≤|t| → Γ t=V (γ t)) ∧ (∀t,|t| < B → Γ t=0) ∧
        (∀t u:ℝ,(B≤t ∧ B≤u) ∨ (t≤ -B ∧ u≤ -B) → dist (Γ t) (Γ u)≤|t-u|) ∧
        ∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖ →
          ‖V p+originalPoleOrientationSign m (coordinateToEuclidean (R p)) • originalPhysicalPlaneQuarterTurn m (X p)-Γ (inner ℝ (X p) m)‖ < ε*‖X p‖:=by
  intro X V
  have unit:‖m‖=1:=by rcases axis with rfl|rfl <;> rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0≤(1:ℝ)),←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  have contains(t:ℝ):t • m∈s.image:=by
    obtain ⟨q,hq⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis zero_lt_one t
    exact ⟨q,by change coordinateToEuclidean (s.position q)=t • m;simpa only [one_smul] using hq⟩
  obtain ⟨γ,cont,location,B,bp,C,cp,tails,grow⟩:=entire_material_axis_conjugate_is_lipschitz_at_both_ends_and_has_linear_vector_growth
    s ck Y (fun p u off d=>let dd:=law p u off d;⟨dd.1,fun v=>(dd.2 v).2.le⟩) m unit contains
  let Γ:=fun t:ℝ=>if B≤|t| then V (γ t) else 0
  have outer(t:ℝ)(h:B≤|t|):Γ t=V (γ t):=ite_eq_left h
  have innerPart(t:ℝ)(h:|t| < B):Γ t=0:=ite_eq_right h.not_ge
  have sizeΓ(t:ℝ):‖Γ t‖≤C+|t|:=by
    by_cases h:B≤|t|
    · rw [outer t h];exact grow t h
    · rw [innerPart t (lt_of_not_ge h),norm_zero];linarith only [cp,abs_nonneg t]
  refine ⟨γ,cont,location,B,bp,Γ,outer,innerPart,?_,?_⟩
  · intro t u side
    have g(v:ℝ)(h:B≤v ∨ v≤ -B):B≤|v|:=by
      rcases h with h|h
      · exact h.trans (le_abs_self _)
      · exact (show B≤ -v by linarith only [h]).trans (neg_le_abs _)
    rw [outer t (g t (side.imp And.left And.left)),outer u (g u (side.imp And.right And.right))]
    exact tails t u side
  intro ε ep
  let F:=fun p=>V p+originalPoleOrientationSign m (coordinateToEuclidean (R p)) • originalPhysicalPlaneQuarterTurn m (X p)
  by_contra missing
  have bad(i:ℕ):∃p:s.carrier,(i:ℝ)+1≤‖X p‖ ∧ ε*‖X p‖≤‖F p-Γ (inner ℝ (X p) m)‖:=by
    by_contra! good
    exact missing ⟨(i:ℝ)+1,by positivity,good⟩
  choose p far big using bad
  let a(i:ℕ):=(‖X (p i)‖)⁻¹
  let f(i:ℕ):=a i • X (p i)
  have rp(i:ℕ):0<‖X (p i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have nm(i:ℕ):‖f i‖=1:=by
    change ‖a i • X (p i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨x,hx,k,inc,cx⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))
  obtain ⟨j,P,L,l,mono,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (a ∘ k) (fun i=>ap _) (sh.comp inc.tendsto_atTop)
  let u:=fun n=>p (k (j n))
  have pos:Tendsto (fun n=>(a ∘ k ∘ j) n • X (u n)) (l:Filter ℕ) (𝓝 x):=
    (cx.comp mono.tendsto_atTop).mono_left finer
  have nz:x≠0:=by intro xx;rw [xx,mem_sphere_zero_iff_norm,norm_zero] at hx;norm_num at hx
  obtain ⟨G,g0,lip,_,cv⟩:=every_original_material_sheet_of_the_nonfillable_surface_has_the_exact_signed_vector_conjugate_profile
    s hs normal hT no horizontal vertical axis common ck Y R law rc unitR orthR ((a ∘ k) ∘ j) ((sh.comp inc.tendsto_atTop).comp mono.tendsto_atTop) finer A org blow reg hits outside
  let b:=a ∘ k ∘ j
  let H:=fun n=>inner ℝ (X (u n)) m
  let t:=inner ℝ x m
  have pp(n):0<b n:=ap _
  have shrink:Tendsto b (l:Filter ℕ) (𝓝 0):=(((sh.comp inc.tendsto_atTop).comp mono.tendsto_atTop).mono_left finer)
  have hh:Tendsto (fun n=>b n*H n) (l:Filter ℕ) (𝓝 t):=by
    simpa only [b,H,t,real_inner_smul_left] using (pos.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=m)))
  have cf:Tendsto (fun n=>b n • F (u n)) (l:Filter ℕ) (𝓝 (G t)):=by
    apply (cv x nz u pos).congr
    intro n;dsimp only [F,X,V,b,Function.comp_def];rw [smul_add,map_smul,smul_comm]
  have ax:Tendsto (fun n=>b n • Γ (H n)) (l:Filter ℕ) (𝓝 (G t)):=by
    by_cases tz:t=0
    · rw [tz,g0];rw [tz] at hh
      have bh:Tendsto (fun n=>b n*C+|b n*H n|) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,abs_zero,add_zero] using (shrink.mul_const C).add hh.abs
      apply squeeze_zero_norm (fun i=>?_) bh
      rw [norm_smul,Real.norm_of_nonneg (pp i).le,abs_mul,abs_of_pos (pp i)]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (sizeΓ (H i)) (pp i).le
    · have nn:t • m≠0:=smul_ne_zero tz (by intro z;rw [z,norm_zero] at unit;norm_num at unit)
      let w:=fun i=>γ (H i)
      have wx(i:ℕ):b i • X (w i)=(b i*H i) • m:=by change b i • coordinateToEuclidean (s.position (γ (H i)))=_;rw [location,smul_smul]
      have wp:Tendsto (fun i=>b i • X (w i)) (l:Filter ℕ) (𝓝 (t • m)):= (hh.smul_const m).congr (fun i=>(wx i).symm)
      have hw:=cv (t • m) nn w wp
      have hhgt:∀ᶠ i in (l:Filter ℕ),B≤|H i|:=by
        have bo:= (shrink.mul_const B).eventually_lt hh.abs (by simpa only [zero_mul] using abs_pos.mpr tz)
        filter_upwards [bo] with i near
        rw [abs_mul,abs_of_pos (pp i)] at near
        exact ((mul_lt_mul_iff_right₀ (pp i)).mp near).le
      have ht:inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
      rw [ht] at hw
      apply hw.congr'
      filter_upwards [hhgt] with i hi
      rw [outer _ hi]
      change b i • V (w i)+_ • originalPhysicalPlaneQuarterTurn m (b i • X (w i))=b i • V (w i)
      rw [wx,originalPhysicalPlaneQuarterTurn_vanishes_on_axis,smul_zero,add_zero]
  have diff:Tendsto (fun i=>b i • (F (u i)-Γ (H i))) (l:Filter ℕ) (𝓝 0):=by
    simpa only [smul_sub,sub_self] using cf.sub ax
  have final:ε≤0:=le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=ε)) (by simpa only [norm_zero] using diff.norm) (fun i=>by
    rw [norm_smul,Real.norm_of_nonneg (pp i).le]
    change ε≤(‖X (u i)‖)⁻¹*_
    rw [←div_eq_inv_mul,le_div_iff₀ (rp _)]
    exact big _)
  exact ep.not_ge final
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complete_original_end_conjugate_is_its_actual_axis_trace_minus_the_signed_planar_quarter_turn_up_to_sublinear_error
