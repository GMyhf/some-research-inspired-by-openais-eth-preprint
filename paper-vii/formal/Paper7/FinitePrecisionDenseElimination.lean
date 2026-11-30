import Paper7.FinitePrecisionFiniteModel
import Mathlib.Algebra.Ring.TransferInstance

/-! Materialized vector backend. All arithmetic results use Vector.ofFn
to construct a fresh dense array, so testing a word bit reads an actual
stored coordinate even after many closure rounds. -/

namespace Paper7.PromisePrecision

open FinitePrecision BinaryElimination

structure Dense (n w:ℕ) where
  entries : Vector (Word w) n
deriving DecidableEq

namespace Dense

variable {n w:ℕ}

def coordinates (n w:ℕ) : Dense n w≃Table n w where
  toFun x i:=x.entries[i]
  invFun f:=⟨Vector.ofFn f⟩
  left_inv x:=by cases x;apply congrArg Dense.mk;ext i hi;simp
  right_inv f:=by funext i;simp

instance : CommRing (Dense n w) := (coordinates n w).commRing
instance : Finite (Dense n w) := Finite.of_equiv (Table n w) (coordinates n w).symm

def iso (n w:ℕ) : Dense n w≃+*Table n w := (coordinates n w).ringEquiv

def unpack (n w:ℕ) : Dense n w→+Table n w := (iso n w).toAddMonoidHom
def pack (n w:ℕ) : Table n w→+Dense n w := (iso n w).symm.toAddMonoidHom

@[simp] theorem unpack_pack (x:Table n w) : unpack n w (pack n w x)=x := (iso n w).apply_symm_apply x
@[simp] theorem pack_unpack (x:Dense n w) : pack n w (unpack n w x)=x := (iso n w).symm_apply_apply x

def full (n w:ℕ) : Flag (Dense n w) ⊤ ⊥ :=
  (wordFlag (unpack n w)).castEnds rfl ((AddMonoidHom.ker_eq_bot_iff _).mpr (iso n w).injective)

theorem full_depth (n w:ℕ) : (full n w).depth=n*w := by rw [full,Flag.depth_cast,wordFlag_depth]

def firstFactor (n w:ℕ) : Flag (Dense n w×Dense n w) ⊤ (AddMonoidHom.fst (Dense n w) (Dense n w)).ker :=
  (wordFlag ((unpack n w).comp (AddMonoidHom.fst _ _))).castEnds rfl (by
    ext x
    change unpack n w x.1=0 ↔ x.1=0
    rw [←map_zero (unpack n w)];exact (iso n w).injective.eq_iff)

theorem firstFactor_depth (n w:ℕ) : (firstFactor n w).depth=n*w := by
  rw [firstFactor,Flag.depth_cast,wordFlag_depth]

def close (n w:ℕ) (inputs:List (Dense n w)) := closureRound (full n w) inputs (n*w)

theorem copied_ring (v:List (Dense n w)) :
    ringGenerated (v.map (unpack n w))=(ringGenerated v).map (iso n w).toRingHom := by
  rw [ringGenerated,ringGenerated,(iso n w).toRingHom.map_closure]
  apply congrArg Subring.closure
  ext x
  exact List.mem_map

theorem close_correct (inputs:List (Dense n w)) :
    generated ((close n w inputs).map (unpack n w))=(ringGenerated (inputs.map (unpack n w))).toAddSubgroup := by
  rw [generated_map,close,←full_depth n w,closure_correct,copied_ring]
  · rfl
  · rw [Nat.card_congr (coordinates n w),table_card,full_depth]

def unitRows (n w:ℕ) := (standard n w).map (pack n w)

theorem unitRows_top (n w:ℕ) : generated (unitRows n w)=⊤ := by
  rw [unitRows,generated_map,standard_generates,AddSubgroup.map_top_of_surjective _ (iso n w).symm.surjective]

def scaled (n w a:ℕ) : Dense n w→+Dense n w :=
  (pack n w).comp ((scalarDouble n w a).comp (unpack n w))

def saturate (n w a:ℕ) (v:List (Dense n w)) : List (Dense n w) :=
  ((firstFactor n w).eliminate (graphRows (scaled n w a) (unitRows n w) v)).rest.map Prod.snd

theorem saturate_correct (a:ℕ) (v:List (Dense n w)) :
    generated ((saturate n w a v).map (unpack n w))=(generated (v.map (unpack n w))).comap (scalarDouble n w a) := by
  rw [generated_map,saturate,graph_kernel_output _ _ (unitRows_top n w),generated_map]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨scaled n w a z,hz,unpack_pack _⟩
  · rintro ⟨u,hu,he⟩
    refine ⟨pack n w x,?_,unpack_pack x⟩
    change pack n w (scalarDouble n w a (unpack n w (pack n w x)))∈generated v
    rw [unpack_pack,←he,pack_unpack];exact hu

def orders {r n:ℕ} (raw:Fin r→Fin n→ℤ) (w:ℕ) : List ℕ→List (Dense n w)
  | []=> close n w ((wordsOfInput w raw).map (pack n w))
  | a::L=> close n w (saturate n w a (orders raw w L))

theorem orders_correct {r n:ℕ} (raw:Fin r→Fin n→ℤ) (w:ℕ) (L:List ℕ) :
    generated ((orders raw w L).map (unpack n w))=generated (computeOrders raw w L) := by
  induction L with
  | nil =>
    rw [orders,close_correct,computeOrders,tableClosure_correct]
    congr 2
    exact List.ext_getElem (by simp) (fun i h1 h2=>by simp)
  | cons a L ih =>
    rw [orders,close_correct,computeOrders,tableClosure_correct,←closure_of_additive_generators,
      ←closure_of_additive_generators (finiteQuotients n w a (computeOrders raw w L)),saturate_correct,
      finiteQuotients_correct,ih]

def project {w p:ℕ} (h:p≤w) : Dense n w→+Dense n p :=
  (pack n p).comp ((projectTables h).comp (unpack n w))

def decision {r n:ℕ} (input:Vector (Vector ℤ n) r) (B p:ℕ) (L:List ℕ) (f:Dense n p) : Bool :=
  let w:=workingWidth n B p
  let v:=(orders (fun (i:Fin r) (s:Fin n)=>input[i][s]) w L).map (project (show p≤w by dsimp [workingWidth,w];omega))
  decide (Flag.applyRows ((full n p).eliminate v).rows f=some 0)

theorem decision_correct {r n:ℕ} (input:Vector (Vector ℤ n) r) (hd:DistinctRows (fun (i:Fin r) (s:Fin n)=>input[i][s]))
    (B p:ℕ) (size:∀(i:Fin r)(s:Fin n),input[i][s].natAbs≤2^B) (L:List ℕ) (f:Dense n p) :
    decision input B p L f=true ↔ Program (fun (i:Fin r) (s:Fin n)=>input[i][s]) L p (unpack n p f) := by
  let raw (i:Fin r) (s:Fin n):=input[i][s]
  let w:=workingWidth n B p
  have hw:p≤w:=by dsimp [w,workingWidth];omega
  let v:=orders raw w L
  let u:=computeOrders raw w L
  change decide (Flag.applyRows ((full n p).eliminate (v.map (project hw))).rows f=some 0)=true ↔ _
  rw [decide_eq_true_eq,←Flag.membership_test,←decideProgram_correct raw hd B p size]
  change f∈generated (v.map (project hw)) ↔ decide (Flag.applyRows ((fullTableFlag n p).eliminate (u.map (projectTables hw))).rows (unpack n p f)=some 0)=true
  rw [decide_eq_true_eq,←Flag.membership_test,generated_map,generated_map]
  have hspan:(generated v).map (unpack n w)=generated u := by
    rw [←generated_map];exact orders_correct raw w L
  rw [←hspan]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨unpack n w z,⟨z,hz,rfl⟩,(unpack_pack _).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    exact ⟨z,hz,(iso n p).injective ((unpack_pack _).trans he)⟩

#print axioms saturate_correct
#print axioms orders_correct
#print axioms decision_correct

end Dense
end Paper7.PromisePrecision
