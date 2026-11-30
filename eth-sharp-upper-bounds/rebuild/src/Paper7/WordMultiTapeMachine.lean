import Paper7.DNNFOriginalBitPointer
import Paper7.WordMemoryBoundedRelation

/-! An ordinary deterministic multitape machine with a finite transition
table, finite control and a fixed finite symbol alphabet represented by bits.
Its source tapes are genuinely indexed by integers in both directions. -/
namespace Paper7.WordSimulation.MultiTape
open DNNF.OrdinaryFile.Writer
variable {q k B : ℕ}

abbrev Query (q k B : ℕ) := Fin q ⊕ (Fin k × Fin B)
abbrev Answer (q k B : ℕ) := Query q k B ⊕ (Fin k × Fin 3)

def queryCode (q k B : ℕ) : Query q k B ≃ Fin (q+k*B) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def answerCode (q k B : ℕ) : Answer q k B ≃ Fin (q+k*B+k*3) :=
  ((queryCode q k B).sumCongr finProdFinEquiv).trans finSumFinEquiv

structure Action (q k B : ℕ) where
  register : Fin q→Bool
  write : Fin k→Fin B→Bool
  move : Fin k→Fin 3

structure Machine (q k B : ℕ) where
  table : Vector (Option (Action q k B)) (2^(q+k*B))

structure Config (q k B : ℕ) where
  register : Fin q→Bool
  head : Fin k→ℤ
  tape : Fin k→ℤ→Fin B→Bool

def read (C : Config q k B) : Query q k B→Bool :=
  Sum.elim C.register (fun (i,h)=>C.tape i (C.head i) h)

def code (v : Query q k B→Bool) : Fin (2^(q+k*B)) := (bitWord (v ∘ (queryCode q k B).symm)).toFin

def decodeKey (i : Fin (2^(q+k*B))) (p : Query q k B) := valueBits i (queryCode q k B p)

theorem decode_code (v : Query q k B→Bool) : decodeKey (code v)=v := by
  funext j
  change (bitWord _).getLsbD (queryCode q k B j).val=v j
  rw [bitWord_digit]
  simp

def stationary (v : Query q k B→Bool) : Action q k B :=
  ⟨fun i=>v (.inl i),fun i j=>v (.inr (i,j)),fun _=>1⟩

def result (M : Machine q k B) (i : Fin (2^(q+k*B))) := M.table[i].getD (stationary (decodeKey i))

def displacement (d : Fin 3) : ℤ := if d=0 then -1 else if d=1 then 0 else 1

def applyAction (a : Action q k B) (C : Config q k B) : Config q k B :=
  ⟨a.register,fun j=>C.head j+displacement (a.move j),
    fun j z h=>if z=C.head j then a.write j h else C.tape j z h⟩

def step (M : Machine q k B) (C : Config q k B) := applyAction (result M (code (read C))) C

def run (M : Machine q k B) (C : Config q k B) : ℕ→Config q k B
  | 0 => C
  | t+1 => step M (run M C t)

theorem halted (M : Machine q k B) (C : Config q k B) (stop : M.table[code (read C)]=none) :
    step M C=C := by
  unfold step result
  rw [stop,Option.getD_none,decode_code]
  cases C with
  | mk reg head tape =>
    change Config.mk reg _ _=Config.mk reg head tape
    congr 1
    · funext i
      simp [stationary,displacement]
    · funext i z h
      by_cases pos : z=head i
      · subst z
        simp [stationary,read]
      · exact if_neg pos

theorem reach (M : Machine q k B) (C : Config q k B) (t : ℕ) (i : Fin k) :
    C.head i-(t:ℤ)≤(run M C t).head i ∧ (run M C t).head i≤C.head i+(t:ℤ) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    change _≤(run M C t).head i+displacement _ ∧ (run M C t).head i+displacement _≤_
    unfold displacement
    split <;> (try split) <;> push_cast <;> omega

def actionBits (a : Action q k B) : Answer q k B→Bool
  | .inl (.inl i) => a.register i
  | .inl (.inr (i,j)) => a.write i j
  | .inr (i,d) => decide (a.move i=d)

def lookup (M : Machine q k B) : Block (Query q k B) (Answer q k B) :=
  (Block.vector _ (fun j=>finiteLookup (q+k*B) (queryCode q k B).symm
    (fun row=>actionBits (result M row) ((answerCode q k B).symm j)))).project (answerCode q k B)

theorem lookup_value (M : Machine q k B) (v : Query q k B→Bool) :
    (lookup M).run v=actionBits (result M (code v)) := by
  funext z
  simp only [lookup,Block.run_project,Block.run_vector,Equiv.symm_apply_apply]
  apply finiteLookup_value
  funext j
  exact (bitWord_digit (v ∘ (queryCode q k B).symm) j).symm

def transitionPrice (q k B : ℕ) := (q+k*B+k*3)*(2^(q+k*B)*(q+k*B+2)+1)

theorem lookup_price (M : Machine q k B) : (lookup M).gates≤transitionPrice q k B := by
  unfold lookup transitionPrice
  rw [Block.gates_project,Block.gates_vector]
  calc
    _ ≤ ∑ _j : Fin (q+k*B+k*3), (2^(q+k*B)*(q+k*B+2)+1) := Finset.sum_le_sum (fun _ _=>finiteLookup_cost ..)
    _ = _ := by simp

end Paper7.WordSimulation.MultiTape
#print axioms Paper7.WordSimulation.MultiTape.halted
#print axioms Paper7.WordSimulation.MultiTape.reach
#print axioms Paper7.WordSimulation.MultiTape.lookup_value
#print axioms Paper7.WordSimulation.MultiTape.lookup_price
