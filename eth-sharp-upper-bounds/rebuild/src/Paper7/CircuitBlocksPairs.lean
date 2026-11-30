import Paper7.CircuitBlocksGeometry
import Mathlib.Data.Nat.Choose.Basic

/-! Build the source's direct AND for each unordered pair of different
primary inputs, followed by a binary XOR tree over those stored results.
The register-address proof refers to the actual two input pins. -/

namespace Paper7.CircuitBlocks.Pairs
open SharedCircuit CircuitEncoding
variable {w n : ℕ}

def list : (w : ℕ) → List (Fin w×Fin w)
  | 0 => []
  | w+1 => (List.finRange w).map (fun i => (0,i.succ))++
      (list w).map (fun p => (p.1.succ,p.2.succ))

theorem list_length (w : ℕ) : (list w).length=w.choose 2 := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [list,List.length_append,List.length_map,List.length_finRange,ih,Nat.choose_succ_succ,
      Nat.choose_one_right]

theorem list_mem (w : ℕ) (i j : Fin w) : (i,j)∈list w ↔ i<j := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [list]
    · simp [list]
    · simp [list]
    · simp [list,ih,Prod.ext_iff,Ne.symm (Fin.succ_ne_zero a)]

def pairGate (p : Fin w×Fin w) : Op (Fin w) n := .binary (·&&·) (.inl p.1) (.inl p.2)

def andTable : (l : List (Fin w×Fin w)) → Program (Op (Fin w)) l.length
  | [] => .empty
  | a::as => (andTable as).push (pairGate a)

theorem and_pins (l : List (Fin w×Fin w)) (i : Fin l.length) :
    direct (andTable l) i=[(l.get i).1,(l.get i).2] := by
  induction l with
  | nil => exact i.elim0
  | cons a as ih => exact Fin.cases rfl (fun j => ih j) i

theorem and_value (l : List (Fin w×Fin w)) (x : Fin w→Bool) (i : Fin l.length) :
    (andTable l).run (Op.value x) i=(x (l.get i).1 && x (l.get i).2) := by
  induction l with
  | nil => exact i.elim0
  | cons a as ih => exact Fin.cases rfl (fun j => ih j) i

def parity : List Bool→Bool := List.foldr Bool.xor false

def combine : (k : ℕ) → {n : ℕ} → Program (Op (Fin w)) n → Wire (Fin w) n →
    (Fin k→Wire (Fin w) n) → Circuit (Fin w)
  | 0,n,p,z,_ => ⟨n,p,z⟩
  | k+1,_,p,z,s => combine k (p.push (.binary Bool.xor z (s 0))) (.inr 0) (fun j => lift (s j.succ))

theorem combine_count (k : ℕ) (p : Program (Op (Fin w)) n) (z : Wire (Fin w) n) (s : Fin k→Wire (Fin w) n) :
    (combine k p z s).gates=n+k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [combine,ih]; omega

theorem combine_pairs (k : ℕ) (p : Program (Op (Fin w)) n) (z : Wire (Fin w) n) (s : Fin k→Wire (Fin w) n)
    (full : AllPairs p) : AllPairs (combine k p z s).table := by
  induction k generalizing n with
  | zero => exact full
  | succ k ih =>
    apply ih
    intro i j less
    obtain ⟨a,t,u⟩ := full i j less
    exact ⟨a.succ,t,u⟩

theorem combine_value (k : ℕ) (p : Program (Op (Fin w)) n) (z : Wire (Fin w) n)
    (s : Fin k→Wire (Fin w) n) (x : Fin w→Bool) :
    (combine k p z s).eval x=Bool.xor (env p x z) (parity (List.ofFn (fun j => env p x (s j)))) := by
  induction k generalizing n with
  | zero => simp [combine,Circuit.eval,parity]
  | succ k ih =>
    rw [combine,ih,List.ofFn_succ]
    simp only [env_lift,parity,List.foldr_cons]
    exact Bool.xor_assoc ..

def aggregate : List (Fin w×Fin w) → Circuit (Fin w)
  | [] => ⟨1,Program.empty.push (.constant false),.inr 0⟩
  | a::as => combine as.length (andTable (a::as)) (.inr (0 : Fin (as.length+1))) (fun i => .inr i.succ)

theorem aggregate_size (l : List (Fin w×Fin w)) :
    (aggregate l).gates=if l=[] then 1 else 2*l.length-1 := by
  cases l with
  | nil => rfl
  | cons a as => rw [aggregate,combine_count]; simp; omega

theorem aggregate_full (l : List (Fin w×Fin w)) (full : ∀i j : Fin w,i<j → (i,j)∈l) :
    AllPairs (aggregate l).table := by
  cases l with
  | nil => intro i j h; exact (List.not_mem_nil (full i j h)).elim
  | cons a as =>
    apply combine_pairs
    intro i j h
    obtain ⟨k,eq⟩ := List.mem_iff_get.mp (full i j h)
    exact ⟨k,by rw [and_pins,eq]; simp,by rw [and_pins,eq]; simp⟩

theorem aggregate_value (l : List (Fin w×Fin w)) (x : Fin w→Bool) :
    (aggregate l).eval x=parity (l.map fun z => x z.1 && x z.2) := by
  cases l with
  | nil => rfl
  | cons a as =>
    rw [aggregate,combine_value]
    change Bool.xor (x a.1 && x a.2)
      (parity (List.ofFn (fun j : Fin as.length => (andTable as).run (Op.value x) j)))=_
    simp only [and_value,List.map_cons,parity,List.foldr_cons]
    congr 2
    exact List.ext_getElem (by simp) (by intro i h k; simp)

def circuit (w : ℕ) := aggregate (list w)

theorem original (w : ℕ) : AllPairs (circuit w).table ∧
    (circuit w).gates=if w.choose 2=0 then 1 else 2*w.choose 2-1 := by
  refine ⟨aggregate_full _ (fun i j h => (list_mem w i j).mpr h),?_⟩
  change (aggregate (list w)).gates=_
  rw [aggregate_size,list_length]
  have eq : list w=[] ↔ w.choose 2=0 := by rw [←list_length,List.length_eq_zero_iff]
  simp only [eq]

end Paper7.CircuitBlocks.Pairs
#print axioms Paper7.CircuitBlocks.Pairs.original
#print axioms Paper7.CircuitBlocks.Pairs.aggregate_value
