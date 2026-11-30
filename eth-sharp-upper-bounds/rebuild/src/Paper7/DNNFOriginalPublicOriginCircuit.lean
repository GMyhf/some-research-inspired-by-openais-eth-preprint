import Paper7.DNNFOriginalPublicOriginLogic
import Paper7.DNNFOriginalPublicOriginSearch

/-! A fixed formula reads the actual postorder flag and the actual
one-hot stack for any candidate time, bag count and compressed row. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula

def endOf (b N : ℕ):=b+(N+1)*((N+2)*(N+1))
structure Input (xs : List Bool) (m : ℤ→Bool) (src b dst : ℕ) : Prop where
  positive : 0<xs.length
  before : src+xs.length≤b
  room : endOf b xs.length≤dst
  events : ∀i<xs.length,m ((src+i:ℕ):ℤ)=source xs i
  stack : ∀t≤xs.length,∀h<xs.length+2,∀j<xs.length+1,m (Memory.addr b xs.length t h j)=lane (history (source xs) t) h j

def byName (b N t h j : Term d) : Formula d:=
  whenLE j N (.bit (Cuboid.operand b (Memory.levels N) (Memory.width N) t h j)) (.fixed false)

theorem named_result (b N t h j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (xs : List Bool) (src dst : ℕ)
    (file : Input xs m src (b.eval v) dst) (len : N.eval v=xs.length)
    (ht:t.eval v≤xs.length) (hh:h.eval v<xs.length+2) :
    (byName b N t h j).Yields v m dst (lane (history (source xs) (t.eval v)) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro hit;change j.eval v-N.eval v=0 at hit
    have bound : j.eval v<xs.length+1:=by omega
    have addr : (Cuboid.operand b (Memory.levels N) (Memory.width N) t h j).eval v=
        Memory.addr (b.eval v) xs.length (t.eval v) (h.eval v) (j.eval v):=by
      rw [Cuboid.operand_value];simp only [Memory.levels,Memory.width,Memory.inc,Term.plus,Term.eval,Bin.eval,len,Memory.addr]
    apply bit_yields
    · rw [addr]
      have end_:=Cuboid.level_end (b.eval v) _ _ (t.eval v) _ _ hh bound
      have more:=Nat.mul_le_mul_right ((xs.length+2)*(xs.length+1)) (Nat.succ_le_succ ht)
      exact (end_.trans_le (Nat.add_le_add_left more _)).trans_le file.room
    · rw [addr];exact file.stack _ ht _ hh _ bound
  · intro hit;change j.eval v-N.eval v≠0 at hit
    have denied : name (history (source xs) (t.eval v)) (h.eval v)≠some (j.eval v):=by
      intro e;have:=bounded_name _ _ _ _ e;omega
    rw [name_bit,decide_eq_false denied];exact fixed_yields ..

def signalCode (src b N w t off j : Term d) (pin : Pin) : Formula d :=
  whenEq t N (nearCode pin w off j false (eqBit zero j) (.fixed false))
    (choose (.bit (src.plus t))
      (nearCode pin w off j true (byName b N t (.constant 1) j) (byName b N t (.constant 2) j))
      (leafCode pin off (byName b N t zero j)))

theorem signal_result (src b N w t off j : Term d) (pin : Pin) (v : Fin d→ℕ) (m : ℤ→Bool) (xs : List Bool) (dst : ℕ)
    (file : Input xs m (src.eval v) (b.eval v) dst) (len : N.eval v=xs.length) (ht:t.eval v≤xs.length) :
    (signalCode src b N w t off j pin).Yields v m dst (signal xs (w.eval v) (t.eval v) (off.eval v) pin (j.eval v)):=by
  unfold signal
  apply branch_yields
  · intro e;rw [if_pos (e.trans len)]
    exact near_result pin w off j false _ _ (equality zero j v m dst) (fixed_yields ..)
  · intro e;have ne:t.eval v≠xs.length:=fun eq_=>e (eq_.trans len.symm)
    rw [if_neg ne]
    have old:t.eval v<xs.length:=by omega
    have cap : b.eval v≤dst:=(Nat.le_add_right _ _).trans file.room
    have pos : 0<xs.length:=file.positive
    have events_ : (Formula.bit (src.plus t)).Yields v m dst (source xs (t.eval v)):=by
      apply bit_yields
      · change src.eval v+t.eval v<dst;have:=file.before;omega
      · exact file.events _ old
    apply choose_yields _ _ _ events_
    · apply near_result
      · apply named_result _ _ _ _ _ v m xs _ _ file len ht;change 1<xs.length+2;omega
      · apply named_result _ _ _ _ _ v m xs _ _ file len ht;change 2<xs.length+2;omega
    · apply leaf_result;apply named_result _ _ _ _ _ v m xs _ _ file len ht;change 0<xs.length+2;omega

def rank (w t k : Term d):=t.plus ((t.minus k).times (inc w))

theorem rank_value (w t k : Term d) (v : Fin d→ℕ) : (rank w t k).eval v=startAt (w.eval v) (t.eval v) (k.eval v):=by
  simp only [rank,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,inc,startAt]

def atom (src b N w i j t k : Term d) (pin : Pin) : Formula d:=
  let pos:=rank w t k
  binary (· && ·) (byName b N t zero k) (whenLE pos i (signalCode src b N w t (i.minus pos) j pin) (.fixed false))

theorem atom_result (src b N w i j t k : Term d) (pin : Pin) (v : Fin d→ℕ) (m : ℤ→Bool) (xs : List Bool) (dst : ℕ)
    (file : Input xs m (src.eval v) (b.eval v) dst) (len : N.eval v=xs.length) (ht:t.eval v≤xs.length) :
    (atom src b N w i j t k pin).Yields v m dst (lane (history (source xs) (t.eval v)) 0 (k.eval v) &&
      part xs (w.eval v) (i.eval v) pin (j.eval v) (t.eval v) (k.eval v)):=by
  let pos:=rank w t k
  have low:=named_result b N t zero k v m xs _ _ file len ht (by change 0<xs.length+2;omega)
  have value_:=signal_result src b N w t (i.minus pos) j pin v m xs dst file len ht
  have body:=lift_le pos i _ _ value_ (fixed_yields false v m dst)
  have test_:=binary_results (· && ·) _ _ low body
  have valPos:=rank_value w t k v
  change pos.eval v=startAt (w.eval v) (t.eval v) (k.eval v) at valPos
  have sub : (i.minus pos).eval v=i.eval v-pos.eval v:=rfl
  change (atom src b N w i j t k pin).Yields v m dst (lane (history (source xs) (t.eval v)) 0 (k.eval v) && _) at test_
  rw [sub,valPos] at test_
  unfold part
  by_cases h : startAt (w.eval v) (t.eval v) (k.eval v) ≤ i.eval v
  · simpa only [if_pos h,decide_eq_true h,Bool.true_and] using test_
  · simpa only [if_neg h,decide_eq_false h,Bool.false_and] using test_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.atom_result
