import Paper7.MainGreedyHashSelect

/-! The minimum uses complete unweighted common-zero counts. All legitimate
models pass every row, so that minimum also minimizes the false survivors.
The distance certificate is needed only on the original surviving nonmodels. -/
namespace Paper7.MainGreedy

def model {α:Type} {m:ℕ} (v:α→Fin m→Bool) (x:α):Bool:=(List.finRange m).all (fun e=>!(v x e))
theorem model_iff {α:Type} {m:ℕ} (v:α→Fin m→Bool) (x:α):model v x=true ↔ ∀i,v x i=false:=by simp [model]

theorem clean {m:ℕ} (v:Fin m→Bool) (h:∀i,v i=false) (r:Row m):parity v r=false:=by
  induction r with
  | nil=>rfl
  | cons e r ih=>simp [parity,h,ih,xor]

def meets {α:Type} {m:ℕ} (v:α→Fin m→Bool) (A:List (Row m)) (x:α):Bool:=A.all (fun r=>!(parity (v x) r))
def alive {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)):=as.filter (meets v A)
def bad {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)):=
  (alive as v A).filter (fun x=>!(model v x))

theorem model_meets {α:Type} {m:ℕ} (v:α→Fin m→Bool) (A:List (Row m)) (x:α) (hm:model v x=true):
    meets v A x=true:=by simp [meets,clean (v x) ((model_iff _ _).mp hm)]

theorem count_split {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)):
    (alive as v A).length=(as.filter (model v)).length+(bad as v A).length:=by
  have exact_:(alive as v A).filter (model v)=as.filter (model v):=by
    rw [alive,List.filter_filter];apply List.filter_congr;intro x _
    cases h:model v x with
    | false=>rfl
    | true=>simp [model_meets v A x h]
  have eq_:=split_count (alive as v A) (model v)
  rw [exact_] at eq_;exact eq_.symm

theorem bad_add {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (r:Row m):
    bad as v (r::A)=tested (bad as v A) v r:=by
  simp only [bad,alive,tested,List.filter_filter]
  apply List.filter_congr;intro x _;simp [meets,Bool.and_left_comm]

def next {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (p:ℕ) (A:List (Row m)):=
  chosen p (fun r=>(alive as v (r::A)).length)::A

theorem step {α:Type} {m p:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (pos:0<m)
    (dist:∀x∈bad as v A,m≤p*hits (v x)):
    4*(bad as v (next as v p A)).length≤3*(bad as v A).length:=by
  let score (r:Row m):=(alive as v (r::A)).length
  let best:=chosen p score
  have min_:= (selected (p:=p) score pos).2.2.1
  have smaller (r:Row m) (hr:r∈rows m p):(bad as v (best::A)).length≤(tested (bad as v A) v r).length:=by
    have hh:=min_ r hr
    change (alive as v (best::A)).length≤(alive as v (r::A)).length at hh
    rw [count_split,count_split,bad_add as v A r] at hh;omega
  have all_:=total_le (rows m p) (fun _=>(bad as v (best::A)).length) _ smaller
  rw [total_const] at all_
  have upper:=(Nat.mul_le_mul_left 4 all_).trans (average _ v pos dist)
  rw [Nat.mul_left_comm 4] at upper
  exact Nat.le_of_mul_le_mul_left upper (by rw [count];exact Nat.pow_pos (by omega))

def freeze {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (p:ℕ) (A:List (Row m)):ℕ→List (Row m)
  | 0=>A
  | j+1=>next as v p (freeze as v p A j)

theorem initial {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (p:ℕ) (A:List (Row m)) (j:ℕ):
    ∀x∈bad as v (freeze as v p A j),x∈bad as v A:=by
  induction j with
  | zero=>exact fun _ a=>a
  | succ j ih=>intro x hx;rw [freeze,next,bad_add] at hx;exact ih x (List.mem_filter.mp hx).1

theorem decay {α:Type} {m p:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (pos:0<m)
    (dist:∀x∈bad as v A,m≤p*hits (v x)) (j:ℕ):
    4^j*(bad as v (freeze as v p A j)).length≤3^j*(bad as v A).length:=by
  induction j with
  | zero=>simp [freeze]
  | succ j ih=>
    have h:=step as v (freeze as v p A j) pos (fun x hx=>dist x (initial _ _ _ _ j x hx))
    calc
      _=4^j*(4*(bad as v (next as v p (freeze as v p A j))).length):=by rw [freeze,pow_succ,Nat.mul_assoc]
      _≤4^j*(3*(bad as v (freeze as v p A j)).length):=Nat.mul_le_mul_left _ h
      _=3*(4^j*(bad as v (freeze as v p A j)).length):=by ring
      _≤3*(3^j*(bad as v A).length):=Nat.mul_le_mul_left _ ih
      _=_:=by rw [pow_succ];ring

theorem all_models {α:Type} {m p n:ℕ} (as:List α) (v:α→Fin m→Bool) (A:List (Row m)) (pos:0<m)
    (nonempty:0<n) (size:as.length≤2^n) (dist:∀x∈bad as v A,m≤p*hits (v x)):
    alive as v (freeze as v p A (3*n))=as.filter (model v):=by
  let B:=freeze as v p A (3*n)
  have count_:(bad as v B).length=0:=by
    have start:(bad as v A).length≤2^n:=((List.length_filter_le ..).trans (List.length_filter_le ..)).trans size
    have end_:=(decay as v A pos dist (3*n)).trans (Nat.mul_le_mul_left _ start)
    change 4^(3*n)*(bad as v B).length≤_ at end_
    have strict:3^(3*n)*2^n<4^(3*n):=by
      rw [pow_mul,pow_mul,←mul_pow]
      exact Nat.pow_lt_pow_left (by decide) nonempty.ne'
    by_contra! h
    have contradiction:4^(3*n)≤4^(3*n)*(bad as v B).length:=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    omega
  apply List.filter_congr;intro x hx
  cases hm:model v x with
  | true=>exact model_meets v B x hm
  | false=>
    cases hv:meets v B x with
    | false=>rfl
    | true=>have mem:x∈bad as v B:=by simp [bad,alive,hx,hm,hv]
            have empty:=List.length_eq_zero_iff.mp count_
            simp [empty] at mem

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.all_models
