import ClauseTalliedIndex

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (takeBit)
open SharpUpper.Canonical (pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

def stepValue (a : Nat) (b : Bool) := 2*a+b.toNat
def highIndex (bs : List Bool) := bs.foldl stepValue 0

theorem foldValue_ge (bs : List Bool) (a : Nat) : a ≤ bs.foldl stepValue a := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    exact (show a ≤ stepValue a b by unfold stepValue; omega).trans (ih _)

theorem prefixValue_le (bs : List Bool) (j : Nat) : highIndex (bs.take j) ≤ highIndex bs := by
  have hd : bs.take j ++ bs.drop j = bs := List.take_append_drop j bs
  conv_rhs => rw [← hd]
  simp only [highIndex,List.foldl_append]
  exact foldValue_ge _ _

structure CountTick where
  inputBits : List Bool
  counter : Nat
  bank : List Bool

def CountTick.word (s : CountTick) := pair s.inputBits (pair (tally (s.counter+1)) s.bank)
def CountTick.src (s : CountTick) := false::s.word
def CountTick.next (s : CountTick) : CountTick :=
  ⟨s.inputBits.tail,
    (if s.inputBits.isEmpty then s.counter else stepValue s.counter (s.inputBits.headD false)), s.bank⟩

private theorem print_parts : Prints CountTick.src
    (fun s=>pair [s.inputBits.headD false] s.inputBits.tail) := by
  let ready := fun s : CountTick=>s.inputBits.headD false :: s.inputBits.tail
  have raw : Prints CountTick.src CountTick.word := dropOne (fun _=>false) _
  have p : Prints CountTick.src ready := by
    apply (raw.first.ifEmpty (constant CountTick.src [false]) raw.first).congr
    rintro ⟨bs,u,tab⟩
    cases bs <;> rfl
  exact p.then_ ((takeBit (fun s : CountTick=>s.inputBits.headD false) (fun s=>s.inputBits.tail)).both
    (dropOne (fun s : CountTick=>s.inputBits.headD false) (fun s=>s.inputBits.tail)))

theorem physical_count_tick : Prints CountTick.src
    (fun s=>s.inputBits.isEmpty::s.next.word) := by
  have raw : Prints CountTick.src CountTick.word := dropOne (fun _=>false) _
  have old : Prints CountTick.src (fun s=>tally (s.counter+1)) := raw.second.first
  have t : Prints CountTick.src (fun s=>tally s.counter) := old.then_ (predecessor CountTick.counter)
  have bit : Prints CountTick.src (fun s=>[s.inputBits.headD false]) := print_parts.first
  have b : Prints CountTick.src (fun s=>tally ((s.inputBits.headD false).toNat+1)) := by
    apply (bit.then_ (substitute (fun s : CountTick=>[s.inputBits.headD false])
      (fun q=>if q then [true,true] else [true]))).congr
    intro s; cases s.inputBits.headD false <;> rfl
  have number : Prints CountTick.src (fun s=>tally (s.next.counter+1)) := by
    apply (raw.first.ifEmpty old ((t.append t).append b)).congr
    intro s
    cases e:s.inputBits with
    | nil => simp [e,CountTick.next]
    | cons q qs =>
      simp only [e,CountTick.next,List.length_cons,Nat.succ_ne_zero,if_false,List.isEmpty_cons,
        Bool.false_eq_true,List.headD_cons]
      have h (i j : Nat) : tally i ++ tally j = tally (i+j) := by
        simp [tally]
      rw [h,h]
      congr 1
      unfold stepValue
      omega
  have tail_ : Prints CountTick.src (fun s=>s.next.inputBits) := print_parts.second
  have ack : Prints CountTick.src (fun s=>[s.inputBits.isEmpty]) := by
    apply (raw.first.ifEmpty (constant CountTick.src [true]) (constant CountTick.src [false])).congr
    intro s; cases s.inputBits <;> rfl
  exact ack.append (tail_.both (number.both raw.second.second))

structure AddressBits where
  rows : List (List Bool)
  big : List Bool
  fits : highIndex big < rows.length

def AddressBits.lookup (s : AddressBits) : ClauseAt := ⟨s.rows,⟨highIndex s.big,s.fits⟩⟩
def AddressBits.state (s : AddressBits) (j : Nat) : CountTick :=
  ⟨s.big.drop j,highIndex (s.big.take j),rowBank s.rows⟩
def AddressBits.src (s : AddressBits) := pair s.big (rowBank s.rows)

theorem count_next (s : AddressBits) (j : Nat) :
    (s.state j).next=s.state (j+1) := by
  have dr : s.big.drop (j+1)=(s.big.drop j).tail := by rw [←List.drop_drop]; simp
  have ta : s.big.take (j+1)=s.big.take j++(s.big.drop j).take 1 := by rw [List.take_add]
  unfold AddressBits.state CountTick.next
  rw [dr,ta]
  cases h:s.big.drop j with
  | nil => simp [highIndex]
  | cons b bs => simp [highIndex,List.foldl_append]

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length _ _

private theorem rowBank_length (xs : List (List Bool)) : xs.length ≤ (rowBank xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,rowBank_cons,plen]
    omega

theorem actual_binary_index_prepared :
    Computes AddressBits.src (fun s=>s.lookup.inp) := by
  let n := fun s : AddressBits=>s.big.length+1
  let tr := fun s : AddressBits=>fun j : Nat=>(s.state j).word
  let loop_ := @computes_trajectory AddressBits n tr (fun _=>Nat.zero_lt_succ _) 5 1
  have start : Prints AddressBits.src (fun s=>tr s 0) := by
    have w := copy AddressBits.src
    exact w.first.both ((constant AddressBits.src [true]).both w.second)
  have maxindex (s : AddressBits) (j : Nat) : highIndex (s.big.take j) ≤ (rowBank s.rows).length := by
    exact (prefixValue_le _ _).trans (s.fits.le.trans (rowBank_length s.rows))
  have steps : Computes (fun p : Σ s : AddressBits, Fin (n s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=n p.1)::tr p.1 (p.2.val+1)) := by
    apply (physical_count_tick.reindex (fun p : Σ s : AddressBits, Fin (n s)=>p.1.state p.2.val)).computes.congr
    intro p
    change (p.1.state p.2.val).inputBits.isEmpty :: (p.1.state p.2.val).next.word = _
    rw [count_next]
    have lt := p.2.isLt
    suffices h : (p.1.big.drop p.2.val).isEmpty=decide (p.2.val+1=n p.1) by
      exact congrArg₂ List.cons h rfl
    dsimp [n] at lt ⊢
    cases e:p.1.big.drop p.2.val with
    | nil =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [show p.2.val=p.1.big.length by omega]
    | cons b bs =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [show p.2.val≠p.1.big.length by omega]
  have g := loop_ (by
    intro s
    simp [n,tr,AddressBits.state,CountTick.word,plen,tally,highIndex]; omega)
    (by
      intro s j hj
      have x := maxindex s j
      simp only [tr,AddressBits.state,CountTick.word,plen,tally,List.length_replicate,
        List.length_drop,Nat.sub_zero,List.take_zero,pow_one] at *
      have z : highIndex []=0 := rfl
      rw [z]
      omega) steps
  have last : Prints (fun s=>tr s (n s)) (fun s=>s.lookup.inp) := by
    let r := copy (fun s : AddressBits=>tr s (n s))
    apply (r.second.second.both r.second.first).congr
    intro s
    simp [n,AddressBits.state,AddressBits.lookup,ClauseAt.inp,
      ClauseAt.state,ClauseAt.current,List.take_of_length_le (by omega : s.big.length≤s.big.length+1)]
  exact start.computes.then_ (g.then_ last.computes)

theorem actual_binary_clause_lookup : Computes AddressBits.src (fun s=>s.lookup.out) :=
  actual_binary_index_prepared.then_ (actual_tallied_index.reindex AddressBits.lookup)

#print axioms physical_count_tick
#print axioms actual_binary_index_prepared
#print axioms actual_binary_clause_lookup
end SharpETH.GeneralSender.ClauseBank
