import Paper7.WilliamsIKWDistance

/-! Full-table nondeterministic list recovery. At most polynomially many
Boolean functions have extensions satisfying many bounded-value tests. -/
noncomputable section
namespace Paper7.WilliamsIKW.Global
open Finset Extension
open scoped BigOperators
variable {A F:Type} [Fintype A] [DecidableEq A] [Field F] [Fintype F] [DecidableEq F]
omit [Field F] [Fintype F] in
def pool (P:A→Finset F):Finset (A×F):=univ.biUnion (fun z=>(P z).image (fun b=>(z,b)))
omit [Field F] [Fintype F] in
theorem pool_size (P:A→Finset F) (D:ℕ) (cap:∀z,(P z).card≤D):(pool P).card≤Fintype.card A*D:=by
  classical
  calc _≤∑z:A,((P z).image (fun b=>(z,b))).card:=Finset.card_biUnion_le
       _≤∑_z:A,D:=Finset.sum_le_sum (fun z _=>Finset.card_image_le.trans (cap z))
       _=_:=by simp
variable (P:(Fin m→F)→Finset F)
def hits (f:Table m):Finset (Fin m→F):=by classical exact univ.filter (fun z=>value f z∈P z)
def graph (f:Table m):Finset ((Fin m→F)×F):=(hits P f).image (fun z=>(z,value f z))
theorem graph_size (f:Table m):(graph P f).card=(hits P f).card:=by
  classical
  exact Finset.card_image_of_injective _ (fun _ _ e=>congrArg Prod.fst e)
theorem graph_in_pool (f:Table m):graph P f⊆pool P:=by
  classical
  intro u h;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp h
  exact Finset.mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨_,(mem_filter.mp hz).2,rfl⟩⟩
theorem intersection (f g:Table m) (ne:f≠g):
    ((graph P f)∩(graph P g)).card≤(m*(Fintype.card F)^m)/(Fintype.card F):=by
  classical
  let T:=graph P f∩graph P g
  have eval (p:(Fin m→F)×F) (inside:p∈T):p.2=value f p.1 ∧ p.2=value g p.1:=by
    obtain ⟨left,right⟩:=mem_inter.mp inside
    obtain ⟨_,_,a⟩:=mem_image.mp left;obtain ⟨_,_,b⟩:=mem_image.mp right
    exact ⟨a ▸ rfl,b ▸ rfl⟩
  have inject:Set.InjOn Prod.fst (↑T:Set ((Fin m→F)×F)):=by
    intro u hu v hv eq_;exact Prod.ext eq_ ((eval _ hu).1.trans ((congrArg (value f) eq_).trans (eval _ hv).1.symm))
  have sub_:T.image Prod.fst⊆agreements (F:=F) f g:=by
    intro z hz;obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
    simpa only [agreements,mem_filter,mem_univ,true_and] using (eval _ hu).1.symm.trans (eval _ hu).2
  exact (Finset.card_image_of_injOn inject).symm.le.trans ((card_le_card sub_).trans
    ((Nat.le_div_iff_mul_le Fintype.card_pos).mpr (global_distance f g ne)))
def candidates (N:ℕ):Finset (Table m):=by
  classical exact univ.filter (fun f=>(Fintype.card F)^m≤N*(hits P f).card)
theorem list_size (N D L:ℕ) (cap:∀z,(P z).card≤D)
    (separate:N*(D*(Fintype.card F)+L^2*m)<L*(Fintype.card F)):
    (candidates P N).card<L:=by
  classical
  let Q:=Fintype.card F;let W:=Q^m;let d:=(m*W)/Q
  have room:0<W:=pow_pos Fintype.card_pos _
  by_contra! large
  obtain ⟨T,subset,size⟩:=Finset.exists_subset_card_eq large
  have lo:L*W≤N*(∑f∈T,(graph P f).card):=calc
    _=∑_f∈T,W:=by simp [size]
    _≤∑f∈T,N*(graph P f).card:=by
      apply sum_le_sum;intro f hf;rw [graph_size];exact (mem_filter.mp (subset hf)).2
    _=_:=(Finset.mul_sum ..).symm
  have hi:=Recovery.overlap T (graph P) d (fun f _ g _ ne=>intersection P f g ne)
  have all_:(T.biUnion (graph P))⊆pool P:=by
    intro z hz;obtain ⟨f,_,hit⟩:=mem_biUnion.mp hz;exact graph_in_pool P f hit
  have pool_: (pool P).card≤W*D:=by simpa [W,Q,Fintype.card_fun] using pool_size P D cap
  have lim:∑f∈T,(graph P f).card≤W*D+L^2*d:=by
    rw [size] at hi;exact hi.trans (Nat.add_le_add_right ((card_le_card all_).trans pool_) _)
  have h0:=lo.trans (Nat.mul_le_mul_left N lim)
  have hd:d*Q≤m*W:=Nat.div_mul_le_self .. 
  have h1:W*(L*Q)≤W*(N*(D*Q+L^2*m)):=calc
    _=(L*W)*Q:=by ring
    _≤(N*(W*D+L^2*d))*Q:=Nat.mul_le_mul_right Q h0
    _=N*(W*D*Q+L^2*(d*Q)):=by ring
    _≤N*(W*D*Q+L^2*(m*W)):=by gcongr
    _=_:=by ring
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left h1 room)) separate

theorem parameters (N D m Q:ℕ) (large:N*(N*D+1)^2*m<Q):
    N*(D*Q+(N*D+1)^2*m)<(N*D+1)*Q:=by nlinarith only [large]
theorem anchors (A:Finset (Table m)) (f:Table m):∃S:Finset (Fin m→Bool),S.card≤A.card ∧
    ∀g∈A,(∀u∈S,g u=f u)→g=f:=by
  classical
  let at_:=fun g:Table m=>if h:g=f then (fun _=>false) else Classical.choose (Function.ne_iff.mp h)
  refine ⟨A.image at_,Finset.card_image_le,?_⟩
  intro g hg agrees;by_contra ne
  have diff:g (at_ g)≠f (at_ g):=by simpa only [at_,dif_neg ne] using Classical.choose_spec (Function.ne_iff.mp ne)
  exact diff (agrees _ (mem_image_of_mem at_ hg))
end Paper7.WilliamsIKW.Global
#print axioms Paper7.WilliamsIKW.Global.list_size
#print axioms Paper7.WilliamsIKW.Global.anchors
