import Paper7.MainGreedyHashMass

/-! A false survivor with at least m/P violated clauses is rejected by at
least a quarter of the actual candidate list. Summing over a survivor bank
costs one copy of each row/assignment pair in the averaging identity. -/
namespace Paper7.MainGreedy

theorem bern (a b:ℕ) (p:ℕ):a^(p+1)+(p+1)*b*a^p≤(a+b)^(p+1):=by
  induction p with
  | zero=>simp
  | succ p ih=>
    have h:=Nat.mul_le_mul_right (a+b) ih
    rw [pow_succ (a+b) (p+1)]
    apply le_trans _ h
    rw [pow_succ a (p+1),pow_succ a p]
    nlinarith [Nat.zero_le ((p+1)*b*b*a^p)]

theorem missed {m p:ℕ} (v:Fin m→Bool) (positive:0<m) (dist:m≤p*hits v):2*(misses v)^p≤m^p:=by
  have part:=partition v
  cases p with
  | zero=>simp at dist;omega
  | succ p=>
    have inequality:=bern (misses v) (hits v) p
    rw [show misses v+hits v=m by omega] at inequality
    have h:=Nat.mul_le_mul_right ((misses v)^p) (show misses v≤(p+1)*hits v by omega)
    rw [pow_succ (misses v) p] at inequality ⊢
    nlinarith only [inequality,h]

def accepted {m:ℕ} (v:Fin m→Bool) (rs:List (Row m)):= (rs.filter (fun r=>!(parity v r))).length

theorem single_bound {m p:ℕ} (v:Fin m→Bool) (positive:0<m) (dist:m≤p*hits v):
    4*accepted v (rows m p)≤3*(2*m)^p:=by
  have eq_:=favored (rows m p) (parity v)
  rw [count,character] at eq_
  have h:=Nat.mul_le_mul_left (2^p) (missed v positive dist)
  have prod_:2*(2*misses v)^p≤(2*m)^p:=by
    simpa only [mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  change 4*((rows m p).filter (fun r=>!(parity v r))).length≤_
  zify at *
  linarith

def total {α:Type} (ls:List α) (f:α→ℕ):ℕ:=(ls.map f).sum
theorem plus_total {α:Type} (ls:List α) (f g:α→ℕ):total ls (fun a=>f a+g a)=total ls f+total ls g:=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>change (_+_)+total ls _=(_+total ls _)+(_+total ls _);rw [ih];omega

theorem times_total {α:Type} (ls:List α) (c:ℕ) (f:α→ℕ):c*total ls f=total ls (fun a=>c*f a):=by
  induction ls with
  | nil=>simp [total]
  | cons a ls ih=>change c*(_+total ls _)=_+total ls _;rw [Nat.mul_add,ih]

theorem total_const {α:Type} (ls:List α) (c:ℕ):total ls (fun _=>c)=ls.length*c:=by
  induction ls with
  | nil=>simp [total]
  | cons a ls ih=>change c+total ls _=(ls.length+1)*c;rw [ih,Nat.add_one_mul,Nat.add_comm]

theorem total_le {α:Type} (ls:List α) (f g:α→ℕ) (bound:∀a∈ls,f a≤g a):total ls f≤total ls g:=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>exact Nat.add_le_add (bound a (by simp)) (ih (fun b hb=>bound b (by simp [hb])))

def tested {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (r:Row m):List α:=as.filter (fun x=>!(parity (v x) r))

theorem flag_sum {α:Type} (xs:List α) (f:α→Bool):total xs (fun x=>if f x then 1 else 0)=(xs.filter f).length:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>change _+total xs _=_;rw [ih];cases h:f a <;>simp [h,Nat.add_comm]

theorem double {α:Type} {m:ℕ} (as:List α) (v:α→Fin m→Bool) (rs:List (Row m)):
    total rs (fun r=>(tested as v r).length)=total as (fun x=>accepted (v x) rs):=by
  induction as with
  | nil=>simp [tested,total,accepted]
  | cons x as ih=>
    have step (r:Row m):(tested (x::as) v r).length=(if !(parity (v x) r) then 1 else 0)+(tested as v r).length:=by
      cases h:parity (v x) r <;>simp [tested,h,Nat.add_comm]
    simp_rw [step];rw [plus_total,flag_sum,ih];rfl

theorem average {α:Type} {m p:ℕ} (as:List α) (v:α→Fin m→Bool) (positive:0<m) (dist:∀a∈as,m≤p*hits (v a)):
    4*total (rows m p) (fun r=>(tested as v r).length)≤(rows m p).length*(3*as.length):=by
  rw [double,times_total]
  calc
    _≤total as (fun _=>3*(2*m)^p):=total_le _ _ _ (fun x hx=>single_bound _ positive (dist x hx))
    _=_:=by rw [total_const,count];ring

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.single_bound
#print axioms Paper7.MainGreedy.average
