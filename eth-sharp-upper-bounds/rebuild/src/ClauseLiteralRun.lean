import ClauseLiteralMap

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeSupportNormalize (records)
open SharpUpper.Canonical.Loop (computes_trajectory)

def MapState.liftTerm (s : MapState) (S : Finset (Fin s.n)) :=
  (CodedTerm.mk s.n s.code s.valid S).inner.out

def MapState.at_ (s : MapState) (j : Nat) : MapState :=
  {s with remaining:=s.remaining.drop j, acc:=s.acc++(s.remaining.take j).flatMap s.liftTerm}

theorem at_zero (s : MapState) : s.at_ 0=s := by cases s; simp [MapState.at_]

theorem at_next (s : MapState) (j : Nat) : (s.at_ j).next=s.at_ (j+1) := by
  have dr : s.remaining.drop (j+1)=(s.remaining.drop j).tail := by rw [←List.drop_drop]; simp
  have ta : s.remaining.take (j+1)=s.remaining.take j++(s.remaining.drop j).take 1 := by rw [List.take_add]
  unfold MapState.next
  change (if (s.remaining.drop j).isEmpty then _ else _) = _
  unfold MapState.at_
  rw [dr,ta]
  cases e : s.remaining.drop j with
  | nil => simp
  | cons x xs =>
    simp [MapState.item,MapState.liftTerm,List.append_assoc]

theorem term_cost (s : MapState) (S : Finset (Fin s.n)) :
    (s.liftTerm S).length≤2*(2*s.n+1) := by
  change (records (CodedTerm.mk s.n s.code s.valid S).inner.terms).length≤_
  rw [records_length]
  change (CodedTerm.mk s.n s.code s.valid S).inner.terms.length * (2*s.n+1) ≤ _
  unfold TermStep.terms
  split <;> simp

theorem map_cost (s : MapState) (xs : List (Finset (Fin s.n))) :
    (xs.flatMap s.liftTerm).length≤xs.length*(2*(2*s.n+1)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul xs.length (2*(2*s.n+1))]
    exact (Nat.add_le_add (term_cost s x) ih).trans (by rw [Nat.add_comm])

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

theorem map_all_terms :
    Computes MapState.frame (fun s=>(MapState.at_ s (s.remaining.length+1)).frame) := by
  have out := @computes_trajectory MapState (fun s=>s.remaining.length+1)
    (fun s j=>(s.at_ j).frame) (fun _=>Nat.zero_lt_succ _) 4 1
  suffices h : Computes (fun s : MapState=>(s.at_ 0).frame)
      (fun s=>(s.at_ (s.remaining.length+1)).frame) by
    have start : Prints MapState.frame (fun s=>(s.at_ 0).frame) :=
      (copy MapState.frame).congr (fun s=>congrArg MapState.frame (at_zero s).symm)
    exact start.computes.then_ h
  apply out
  · intro s
    rw [at_zero]
    simp only [MapState.frame,plen,records_length,pow_one]
    have h := Nat.le_mul_of_pos_right s.remaining.length (by omega : 0<2*s.n+1)
    omega
  · intro s j hj
    rw [at_zero]
    have mc := map_cost s (s.remaining.take j)
    have q : (s.remaining.take j).length≤s.remaining.length := by simp
    have w := Nat.mul_le_mul_right (2*(2*s.n+1)) q
    have r := Nat.mul_le_mul_right (2*s.n+1)
      (show (s.remaining.drop j).length≤s.remaining.length by simp)
    simp only [MapState.at_,MapState.frame,MapState.meta,plen,records_length,List.length_append,pow_one]
    nlinarith
  · apply (actual_map_step.reindex (fun p : Σ s : MapState, Fin (s.remaining.length+1)=>p.1.at_ p.2.val)).congr
    intro p
    change (p.1.at_ p.2.val).remaining.isEmpty :: (p.1.at_ p.2.val).next.frame = _
    rw [at_next]
    have h : (p.1.at_ p.2.val).remaining.isEmpty=decide (p.2.val+1=p.1.remaining.length+1) := by
      change (p.1.remaining.drop p.2.val).isEmpty=_
      have lp := p.2.isLt
      cases e : p.1.remaining.drop p.2.val with
      | nil =>
        have z := congrArg List.length e
        simp [List.length_drop] at z
        simp [show p.2.val=p.1.remaining.length by omega]
      | cons x xs =>
        have z := congrArg List.length e
        simp [List.length_drop] at z
        simp [show p.2.val≠p.1.remaining.length by omega]
    rw [h]

structure LiteralBatch where
  n : Nat
  code : Nat
  valid : code/2<n
  terms : List (Finset (Fin n))

def LiteralBatch.seed (s : LiteralBatch) : MapState := ⟨s.n,s.code,s.valid,s.terms,[]⟩
def LiteralBatch.input (s : LiteralBatch) := pair s.seed.meta (records s.terms)
def LiteralBatch.out (s : LiteralBatch) := s.terms.flatMap s.seed.liftTerm

theorem actual_literal_batch : Computes LiteralBatch.input LiteralBatch.out := by
  have raw := copy LiteralBatch.input
  let start_ : LiteralBatch→List Bool := fun s=>s.seed.frame
  let done := fun s : LiteralBatch=>s.seed.at_ (s.seed.remaining.length+1)
  let frame_ : LiteralBatch→List Bool := fun s=>(done s).frame
  have initial : Prints LiteralBatch.input start_ :=
    raw.first.both (raw.second.both (constant LiteralBatch.input []))
  have run_ : Computes start_ frame_ :=
    @Computes.reindex MapState LiteralBatch MapState.frame
      (fun s=>(s.at_ (s.remaining.length+1)).frame) map_all_terms LiteralBatch.seed
  have body := @Computes.then_ LiteralBatch LiteralBatch.input start_ frame_ initial.computes run_
  apply body.then_
  have last : Prints (fun s=>(done s).frame) (fun s=>(done s).acc) := (copy _).second.second
  apply last.computes.congr
  intro s
  change []++(s.terms.take (s.terms.length+1)).flatMap s.seed.liftTerm = _
  rw [List.take_of_length_le (by omega : s.terms.length ≤ s.terms.length+1)]
  rfl

#print axioms at_next
#print axioms map_all_terms
#print axioms actual_literal_batch
end SharpETH.GeneralSender.ClauseBank
