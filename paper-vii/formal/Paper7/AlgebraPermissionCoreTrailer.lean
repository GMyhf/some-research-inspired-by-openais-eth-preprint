import Paper7.AlgebraPermissionCoreEmbedding
import Paper7.AlgebraPermissionConnectorOrder
import Paper7.AlgebraPermissionSecretSurvivors

/-! The arena is fixed before the graph is supplied. All remaining
vertices admit a directed cyclic order and a break whose incoming and
outgoing physical arcs are allowed. -/
namespace Paper7.PermissionCoreTrailer

open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionCoreEmbedding PermissionBundleFrame PermissionPhysicalSecret PermissionSecretSurvivors
open scoped BigOperators Classical

variable {V X:Type} [DecidableEq V] [Fintype X] [DecidableEq X]

def rest (R:Finset V) (A D:V) (f:X↪V) := R\({A,D}∪univ.map f)

omit [DecidableEq X] in
theorem rest_size (R:Finset V) (A D:V) (f:X↪V) : R.card≤(rest R A D f).card+(2+Fintype.card X) := by
  have n : ({A,D}:Finset V).card≤2:=(card_insert_le ..).trans (by simp)
  have rem: R.card≤(rest R A D f).card+(({A,D}:Finset V)∪univ.map f).card:=card_le_card_sdiff_add_card
  have union:=card_union_le ({A,D}:Finset V) (univ.map f)
  rw [card_map,card_univ] at union
  omega

theorem trailer (F:Finset (Arc V)) (U:Finset V) (last exit:V) (d:ℕ)
    (deg:∀v∈U,degree F v≤d) (a:degree F last≤d) (b:degree F exit≤d) (room:8*d+1<U.card) :
    ∃z:CycleCompletion.Spanning U,∃y:U,(∀j:U,¬banned F j.val (z.val j).val) ∧
      ¬banned F last (z.val y).val ∧ ¬banned F y.val exit := by
  let incl:U↪V:=Function.Embedding.subtype _
  obtain ⟨z,clear⟩:=PermissionConnectorOrder.order F incl incl d (fun j=>deg j.val j.property)
    (fun j=>deg j.val j.property) (by simpa using room)
  let badIn:Finset U:=univ.filter (fun y:U=>banned F last (z.val y).val)
  let badOut:Finset U:=univ.filter (fun y:U=>banned F y.val exit)
  have n:badIn.card≤d:= (card_le_card_of_injOn (fun y:U=>(z.val y).val)
    (fun _ h=>neighbours_cover F last _ (Or.inl (mem_filter.mp h).2))
    (Subtype.val_injective.comp z.val.injective).injOn).trans ((neighbours_card F last).trans a)
  have m:badOut.card≤d:= (card_le_card_of_injOn (fun y:U=>y.val)
    (fun _ h=>neighbours_cover F exit _ (Or.inr (mem_filter.mp h).2))
    Subtype.val_injective.injOn).trans ((neighbours_card F exit).trans b)
  have cap:= (card_union_le badIn badOut).trans (Nat.add_le_add n m)
  have large: (badIn∪badOut).card < (univ:Finset U).card := by rw [card_univ,Fintype.card_coe];omega
  obtain ⟨y,_,ok⟩:=exists_mem_notMem_of_card_lt_card large
  exact ⟨z,y,clear,fun h=>ok (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),
    fun h=>ok (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

variable {N K:ℕ} (s:Frame (CopyCuts.Edge N) K) (z:CycleCompletion.Spanning (Fin N))

theorem arena (large:10000≤N) (small:beta*(avoided s z).card≤9*N) :
    ∃R:Finset (Fin N),R.card=N/1000 ∧ (∀v∈R,v∉avoided s z) ∧
      ∃A∈R,∃D∈R,A≠D := by
  let safe:=(avoided s z)ᶜ
  have size:N/1000≤safe.card:=by dsimp [safe];rw [card_compl,Fintype.card_fin];unfold beta at small;omega
  obtain ⟨R,sub,n⟩:=exists_subset_card_eq size
  have many:1<R.card:=by omega
  obtain ⟨A,hA⟩:=card_pos.mp (by omega : 0<R.card)
  obtain ⟨D,hD,ne⟩:=exists_mem_ne many A
  exact ⟨R,n,fun _ h=>mem_compl.mp (sub h),A,hA,D,hD,ne.symm⟩

theorem planted (large:10000≤N) (R:Finset (Fin N)) (A D:Fin N) (inA:A∈R) (inD:D∈R)
    (size:R.card=N/1000) (pure:∀v∈R,v∉avoided s z) (J:Finset (Arc X)) (t:X)
    (degreeJ:∀v,degree J v≤3) (n:Fintype.card X≤N/4000) :
    let F:=prohibited s z
    ∃f:X↪Fin N,(∀x,f x∈R ∧ f x≠A ∧ f x≠D ∧ ¬banned F A (f x)) ∧
      (∀x y,banned J x y→¬banned F (f x) (f y)) ∧
      let U:=rest R A D f
      ∃h:CycleCompletion.Spanning U,∃y:U,(∀j:U,¬banned F j.val (h.val j).val) ∧
        ¬banned F (f t) (h.val y).val ∧ ¬banned F y.val D := by
  let F:=prohibited s z
  let d:=N/beta
  have degreeR (v:Fin N) (h:v∈R):degree F v≤d:=by
    have a:=(PermissionPureVertices.pure z F (compelled s z) v (pure v h)).2
    rw [Fintype.card_fin] at a
    apply (Nat.le_div_iff_mul_le (by decide : 0<beta)).mpr
    exact (Nat.mul_comm ..).trans_le a
  have allow:Fintype.card X+2+4*d≤R.card:=by dsimp [d,beta];omega
  obtain ⟨f,inside,good⟩:=embed F J R A D d inA degreeR degreeJ allow
  let U:=rest R A D f
  have lower:=rest_size R A D f
  have space:8*d+1<U.card:=by change R.card≤U.card+(2+Fintype.card X) at lower;dsimp [d,beta];omega
  exact ⟨f,inside,good,trailer F U (f t) D d (fun _ h=>degreeR _ (mem_sdiff.mp h).1)
    (degreeR _ (inside t).1) (degreeR D inD) space⟩

#print axioms trailer
#print axioms arena
#print axioms planted
end Paper7.PermissionCoreTrailer
