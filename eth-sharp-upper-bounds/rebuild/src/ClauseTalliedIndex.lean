import ClauseLiteralRun

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

def rowBank (xs : List (List Bool)) : List Bool := serial xs
@[simp] theorem rowBank_nil : rowBank []=[] := rfl

theorem rowBank_cons (x : List Bool) (xs : List (List Bool)) :
    rowBank (x::xs) = pair x (rowBank xs) := by
  simp [rowBank,serial, SharpETH.Compact.NativeSupportNormalize.pair_cat]

theorem rowBank_drop (xs : List (List Bool)) (j : Nat) :
    (rowBank (xs.drop j)).length ≤ (rowBank xs).length := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons,rowBank_cons, show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length]
      have h := ih j
      omega

structure ClauseAt where
  rows : List (List Bool)
  j : Fin rows.length

def ClauseAt.current (s : ClauseAt) (i : Nat) := s.rows.drop (min s.j.val i)
def ClauseAt.state (s : ClauseAt) (i : Nat) :=
  pair (rowBank (s.current i)) (tally (s.j.val-i+1))
def ClauseAt.inp (s : ClauseAt) := s.state 0
def ClauseAt.out (s : ClauseAt) := s.rows[s.j.val]

private theorem at0 (s : ClauseAt) : s.inp = pair (rowBank s.rows) (tally (s.j.val+1)) := by
  simp [ClauseAt.inp,ClauseAt.state,ClauseAt.current]

private theorem next_current (s : ClauseAt) (i : Nat) (h : i<s.j.val) :
    s.current (i+1) = (s.current i).tail := by
  simp only [ClauseAt.current, min_eq_right (by omega : i+1 ≤ s.j.val),min_eq_right (by omega : i ≤ s.j.val)]
  rw [← List.drop_drop]
  simp

private theorem bound_state (s : ClauseAt) (i : Nat) :
    (s.state i).length ≤ (s.state 0).length := by
  have h := rowBank_drop s.rows (min s.j.val i)
  simp only [ClauseAt.state,ClauseAt.current,min_zero,List.drop_zero,
    show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length,
    tally,List.length_replicate,Nat.sub_zero]
  omega

private theorem next_tick :
    Computes (fun p : Σ s : ClauseAt, Fin (s.j.val+1) => false::p.1.state p.2.val)
      (fun p=>decide (p.2.val+1=p.1.j.val+1)::p.1.state (p.2.val+1)) := by
  let A := Σ s : ClauseAt, Fin (s.j.val+1)
  let src : A → List Bool := fun p=>false::p.1.state p.2.val
  let current : A → List (List Bool) := fun p=>p.1.current p.2.val
  let rem : A → Nat := fun p=>p.1.j.val - p.2.val
  have whole : Prints src (fun p=>p.1.state p.2.val) :=
    dropOne (fun _=>false) _
  have bank : Prints src (fun p=>rowBank (current p)) := whole.first
  have count : Prints src (fun p=>tally (rem p+1)) := whole.second
  have lower : Prints src (fun p=>tally (rem p)) := count.then_ (predecessor rem)
  have tail_ : Prints src (fun p=> rowBank (current p).tail) := by
    have t : Prints src (fun p=>rowBank (current p)) := bank
    obtain ⟨D,o,f,C,e,clk,h⟩ :=
      (snd_ (fun p : A=>(current p).headD []) (fun p=>rowBank (current p).tail))
    apply t.then_
    exact ⟨D,o,f,C,e,clk,by
      intro p
      cases q : current p with
      | nil =>
        have hi := p.2.isLt
        have hj := p.1.j.isLt
        have l := congrArg List.length q
        simp [current,ClauseAt.current,List.length_drop] at l
        omega
      | cons x xs =>
        simpa [q,rowBank_cons] using h p⟩
  have yes := bank.both count
  have no := tail_.both lower
  have b := lower.ifEmpty (constant src [true]) (constant src [false])
  apply (b.append (lower.ifEmpty yes no)).computes.congr
  intro p
  have hi := p.2.isLt
  by_cases hp : p.2.val = p.1.j.val
  · simp [rem,tally,hp,ClauseAt.state,ClauseAt.current,current]
  · have le : p.2.val<p.1.j.val := by omega
    have dr := next_current p.1 p.2.val le
    have z : p.1.j.val-p.2.val≠0 := by omega
    have r : p.1.j.val-(p.2.val+1)+1=p.1.j.val-p.2.val := by omega
    simp [rem,tally,z,hp,current,ClauseAt.state,dr,r]

theorem actual_tallied_index : Computes ClauseAt.inp ClauseAt.out := by
  have loop_ := @computes_trajectory ClauseAt (fun s=>s.j.val+1) ClauseAt.state
    (fun _=>Nat.zero_lt_succ _) 1 1
  have run := loop_ (by
      intro s
      change s.j.val+1 ≤ 1*((s.inp).length+1)^1
      rw [at0]
      simp only [show ∀ a b, (pair a b).length=2*a.length+1+b.length from pair_length,
        tally,List.length_replicate,one_mul,pow_one]
      omega)
    (fun s i _=>(bound_state s i).trans (by simp)) next_tick
  have out_ : Prints (fun s=>s.state (s.j.val+1)) ClauseAt.out := by
    have base := copy (fun s : ClauseAt=>s.state (s.j.val+1))
    have bb : Prints (fun s : ClauseAt=>s.state (s.j.val+1))
      (fun s=>pair s.out (rowBank (s.rows.drop (s.j.val+1)))) := by
      apply base.first.congr
      intro s
      have eq := List.drop_eq_getElem_cons (l:=s.rows) s.j.isLt
      change rowBank (s.rows.drop (min s.j.val (s.j.val+1))) =
        pair s.out (rowBank (s.rows.drop (s.j.val+1)))
      rw [min_eq_left (Nat.le_succ _),eq,rowBank_cons,ClauseAt.out]
    exact bb.first
  exact run.then_ out_.computes

#print axioms actual_tallied_index
end SharpETH.GeneralSender.ClauseBank
