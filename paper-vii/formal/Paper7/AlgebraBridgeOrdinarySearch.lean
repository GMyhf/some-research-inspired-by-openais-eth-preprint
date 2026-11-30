import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! A real sequential first-true scan. The current index and the
one-based first accepted index are stored as occupied unary files.
The output zero means no true cell, including an all-zero bit bank. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Search where
  n:ℕ
  positive:0<n
  tests:Fin n→Bool

namespace Search
def raw (p:Search):Word:=pair (tally p.n) (table p.tests)
def found (p:Search) (j:ℕ):Option (Fin p.n):=((List.finRange p.n).take j).find? p.tests
def record (p:Search) (j:ℕ):ℕ:=(p.found j).elim 0 (fun i=>i.val+1)
def frame (p:Search) (j:ℕ):Word:=pair p.raw (pair (tally j) (tally (p.record j)))
abbrev Live:=Σp:Search,Fin p.n
def current (p:Live):Word:=p.1.frame p.2.val

theorem initial (p:Search):p.record 0=0:=rfl

theorem next (p:Search) (j:Fin p.n):
    p.record (j.val+1)=if p.record j.val=0 ∧ p.tests j=true then j.val+1 else p.record j.val:=by
  have advance:p.found (j.val+1)=(p.found j.val).orElse (fun _=>if p.tests j then some j else none):=by
    unfold found
    rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using j.isLt),List.find?_append]
    simp only [List.getElem_finRange,List.find?_cons,List.find?_nil]
    have value:(List.finRange p.n)[j.val]'(by simpa only [List.length_finRange] using j.isLt)=j:=by
      apply Fin.ext;simp
    simp only [List.getElem_finRange] at value
    rw [value]
    cases p.tests j <;>cases ((List.finRange p.n).take j.val).find? p.tests <;>rfl
  unfold record
  rw [advance]
  cases h:p.found j.val with
  | none=>cases p.tests j <;>simp
  | some i=>simp

theorem record_bound (p:Search) (j:ℕ):p.record j≤p.n:=by
  unfold record
  cases p.found j with
  | none=>simp
  | some i=>exact i.isLt

theorem step:Computes current
    (fun p=>decide (p.2.val+1=p.1.n)::p.1.frame (p.2.val+1)):=by
  have src:Computes current current:=(copy current).computes
  have original_:Computes current (fun p=>p.1.raw):=src.first
  have j:N current (fun p=>p.2.val):=src.second.first
  have old:N current (fun p=>p.1.record p.2.val):=src.second.second
  have bit:=table_read (fun p:Live=>p.1.n) (fun p=>p.1.tests) Sigma.snd j src.first.second
  have inc:=plus j (const current 1)
  have update:=chooseN (and_ (equals old (const current 0)) bit) inc old
  have fresh:N current (fun p=>p.1.record (p.2.val+1)):=by
    apply update.congr
    intro p;dsimp only
    rw [next]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ((equals inc src.first.first).append (original_.both (inc.both fresh))).congr (fun _=>rfl)

theorem state_size (p:Search) (j:ℕ) (hj:j≤p.n):
    (p.frame j).length≤8*(p.raw.length+1)^1:=by
  have hr:=record_bound p j
  simp only [frame,raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,table_size,pow_one]
  omega

theorem computed:N raw (fun p=>p.record p.n):=by
  have start:Prints raw (fun p=>p.frame 0):=
    (copy raw).both ((constant raw []).both (constant raw []))
  have finish:Prints (fun p:Search=>p.frame p.n) (fun p=>tally (p.record p.n)):=
    (copy _).second.second
  have rounds (p:Search):p.n≤1*(p.raw.length+1)^1:=by
    simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one]
    omega
  exact Loops.bounded raw _ Search.n frame Search.positive 8 1 state_size 1 1 rounds start finish step

theorem complete (p:Search):p.found p.n=(List.finRange p.n).find? p.tests:=by
  unfold found
  rw [List.take_of_length_le (by simp only [List.length_finRange,le_refl])]

end Search
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Search.computed
#print axioms Paper7.PermissionBridgeOrdinary.Search.complete
