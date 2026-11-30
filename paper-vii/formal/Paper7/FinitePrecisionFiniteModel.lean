import Paper7.FinitePrecisionPromiseDecision
import Paper7.FinitePrecisionPromiseBound
import Paper7.FinitePrecisionFiniteClosure
import Paper7.FinitePrecisionFinitePreimage

/-! The executable modular recurrence computes exactly the reductions of
the localized orders. A computable input-size bound chooses the working
modulus without constructing any Smith form or enumerating all tables. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open BinaryElimination
open TruncatedProbeMenu (Base reduce)

variable {S : Type*}

noncomputable def redHom (S:Type*) (w:ℕ) : (S→Base)→+*(S→Word w) where
  toFun:=reduceVec w
  map_one':=funext fun _=>map_one _
  map_zero':=funext fun _=>map_zero _
  map_add':=reduceVec_add w
  map_mul' x y:=funext fun s=>map_mul _ (x s) (y s)

noncomputable def finiteOrder (A:Subalgebra Base (S→Base)) (w:ℕ) : Subring (S→Word w) :=
  A.toSubring.map (redHom S w)

theorem finiteOrder_mem (A:Subalgebra Base (S→Base)) (w:ℕ) (f:S→Word w) :
    f∈finiteOrder A w ↔ ∃v∈A,reduceVec w v=f := Iff.rfl

theorem conductor_preimage (A:Subalgebra Base (S→Base)) (w:ℕ) (hc:∀v,scale w v∈A)
    (x:S→Base) : reduceVec w x∈finiteOrder A w ↔ x∈A := by
  rw [finiteOrder_mem]
  refine ⟨?_,fun h=>⟨x,h,rfl⟩⟩
  rintro ⟨v,hv,e⟩
  obtain ⟨z,hz⟩:=equal_reductions.mp e.symm
  have h:=A.add_mem (hz ▸ hc z : x-v∈A) hv
  simpa only [sub_add_cancel] using h

theorem reduction_adjoin (E:Set (S→Base)) (w:ℕ) :
    finiteOrder (Algebra.adjoin Base E) w=Subring.closure (reduceVec w '' E) := by
  let R:=Subring.closure (reduceVec w '' E)
  apply le_antisymm
  · rintro f ⟨v,hv,rfl⟩
    change reduceVec w v∈R
    induction hv using Algebra.adjoin_induction with
    | mem z hz => exact Subring.subset_closure ⟨z,hz,rfl⟩
    | algebraMap r =>
      have e : reduceVec w (algebraMap Base (S→Base) r)=((reduce w r).val:S→Word w) :=
        funext fun _=>(ZMod.natCast_zmod_val (reduce w r)).symm
      rw [e];exact natCast_mem R _
    | add x y _ _ hx hy => rw [reduceVec_add];exact R.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [show reduceVec w (x*y)=reduceVec w x*reduceVec w y from map_mul (redHom S w) x y]
      exact R.mul_mem hx hy
  · apply Subring.closure_le.mpr
    rintro f ⟨v,hv,rfl⟩
    exact ⟨v,Algebra.subset_adjoin hv,rfl⟩

theorem finite_quotient_set (A:Subalgebra Base (S→Base)) (w a:ℕ) (hc:∀v,scale w v∈A) :
    reduceVec w '' quotients a A =
      {f:S→Word w | (fun s=>(2:Word w)^a*f s)∈finiteOrder A w} := by
  have scaled (z:S→Base) : reduceVec w (scale a z)=(fun s=>(2:Word w)^a*reduceVec w z s) := by
    funext s;simp only [reduceVec,scale,map_mul,map_pow,show reduce w (2:Base)=2 from map_natCast _ 2]
  ext f
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨scale a z,hz,scaled z⟩
  · intro h
    refine ⟨liftVec w f,?_,reduce_lift w f⟩
    apply (conductor_preimage A w hc _).mp
    rw [scaled,reduce_lift]
    exact h

theorem closure_of_additive_generators {R:Type*} [CommRing R] (v:List R) :
    Subring.closure (generated v:Set R)=ringGenerated v := by
  apply le_antisymm
  · exact Subring.closure_le.mpr (show generated v≤(ringGenerated v).toAddSubgroup from
      (generated_le v _).mpr (fun _ h=>Subring.subset_closure h))
  · exact Subring.closure_le.mpr (fun _ h=>Subring.subset_closure (in_generated h))

def wordsOfInput {r n:ℕ} (w:ℕ) (raw:Fin r→Fin n→ℤ) : List (Table n w) :=
  List.ofFn (fun i s=>(raw i s:Word w))

def computeOrders {r n:ℕ} (raw:Fin r→Fin n→ℤ) (w:ℕ) : List ℕ→List (Table n w)
  | []=>tableClosure n w (wordsOfInput w raw)
  | a::L=>tableClosure n w (finiteQuotients n w a (computeOrders raw w L))

theorem conductor_raise {A:Subalgebra Base (S→Base)} {C w:ℕ} (h:C≤w) (hc:∀v,scale C v∈A)
    (v:S→Base) : scale w v∈A := by
  have e : scale w v=scale (w-C) (scale C v) := by
    funext s;simp only [scale,←mul_assoc,←pow_add,Nat.sub_add_cancel h]
  exact e ▸ scale_mem (w-C) (hc v)

theorem computed_order {r n:ℕ} (raw:Fin r→Fin n→ℤ) (hd:DistinctRows raw) (w:ℕ)
    (hw:conductorBound raw hd≤w) (L:List ℕ) :
    generated (computeOrders raw w L)=(finiteOrder (scheduleOrder raw L) w).toAddSubgroup := by
  induction L with
  | nil =>
    rw [computeOrders,tableClosure_correct]
    apply congrArg Subring.toAddSubgroup
    change ringGenerated (wordsOfInput w raw)=finiteOrder (Algebra.adjoin Base _) w
    rw [reduction_adjoin]
    apply congrArg Subring.closure
    ext f
    change (f∈List.ofFn (fun i s=>(raw i s:Word w))) ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,Set.mem_range_self i,funext fun s=>map_intCast _ _⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,funext fun s=>(map_intCast _ _).symm⟩
  | cons a L ih =>
    rw [computeOrders,tableClosure_correct]
    apply congrArg Subring.toAddSubgroup
    change ringGenerated _=finiteOrder (Algebra.adjoin Base _) w
    rw [reduction_adjoin,finite_quotient_set _ w a (conductor_raise hw (schedule_conductor raw hd L)),
      ←closure_of_additive_generators]
    apply congrArg Subring.closure
    rw [finiteQuotients_correct,ih]
    ext f
    change (fun s=>(2:Word w)^(min a w)*f s)∈finiteOrder (scheduleOrder raw L) w ↔ _
    rw [capped_scalar];rfl

def projectTables {S:Type*} {p w:ℕ} (hw:p≤w) : (S→Word w)→+(S→Word p) where
  toFun f s:=narrow hw (f s)
  map_zero':=funext fun _=>map_zero _
  map_add' f g:=funext fun s=>map_add _ (f s) (g s)

theorem project_order {p w:ℕ} (h:p≤w) (A:Subalgebra Base (S→Base)) :
    (finiteOrder A w).toAddSubgroup.map (projectTables h)=(finiteOrder A p).toAddSubgroup := by
  ext x
  have e (v:S→Base) : projectTables h (reduceVec w v)=reduceVec p v := funext fun s=>reduce_narrow h (v s)
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(e v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,e v⟩

def workingWidth (n B p:ℕ) := (n-1)*(B+1)+p+1

def decideProgram {r n:ℕ} (raw:Fin r→Fin n→ℤ) (B p:ℕ) (L:List ℕ) (f:Table n p) : Bool :=
  let w:=workingWidth n B p
  let v:=(computeOrders raw w L).map (projectTables (show p≤w by dsimp [w,workingWidth];omega))
  decide (Flag.applyRows ((fullTableFlag n p).eliminate v).rows f=some 0)

theorem decideProgram_correct {r n:ℕ} (raw:Fin r→Fin n→ℤ) (hd:DistinctRows raw) (B p:ℕ)
    (size:∀i s,(raw i s).natAbs≤2^B) (L:List ℕ) (f:Table n p) :
    decideProgram raw B p L f=true ↔ Program raw L p f := by
  let w:=workingWidth n B p
  have hw : p≤w := by dsimp [w,workingWidth];omega
  have hc : conductorBound raw hd≤w := by
    have h:=conductor_bit_bound raw hd B size
    rw [Fintype.card_fin] at h
    dsimp [w,workingWidth];omega
  let v:=(computeOrders raw w L).map (projectTables hw)
  change decide (Flag.applyRows ((fullTableFlag n p).eliminate v).rows f=some 0)=true ↔ _
  rw [decide_eq_true_eq,←Flag.membership_test]
  change f∈generated ((computeOrders raw w L).map (projectTables hw)) ↔ _
  rw [generated_map,computed_order raw hd w hc L,project_order,arbitrary_promise_iff]
  exact exists_congr fun z=>and_congr_right fun _=>⟨congrFun,funext⟩

#print axioms computed_order
#print axioms decideProgram_correct

end Paper7.PromisePrecision
