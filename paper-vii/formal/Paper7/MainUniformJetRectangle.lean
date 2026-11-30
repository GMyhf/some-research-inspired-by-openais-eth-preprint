import Paper7.MainUniformJetColumn

/-! Consecutive fixed-length blocks preserve all earlier results. Width,
start and output offsets are explicit natural numbers in the eventual file. -/
namespace Paper7.MainUniform.JetCompilation.Rectangle
open Dag

def list (f:ℕ→List Row) (n:ℕ):List Row:=(List.range n).flatMap f

theorem next (f:ℕ→List Row) (n:ℕ):list f (n+1)=list f n++f n:=by simp only [list,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem length_ (f:ℕ→List Row) (n L:ℕ) (shape:∀k < n,(f k).length=L):(list f n).length=n*L:=by
  induction n with
  | zero=>simp [list]
  | succ n ih=>rw [next,List.length_append,ih (fun k h=>shape k (Nat.lt_succ_of_lt h)),shape n (Nat.lt_succ_self _),Nat.succ_mul]

theorem behind {k n L u:ℕ} (older:k < n) (inside:u < L) (base:ℕ):base+k*L+u < base+n*L:=by
  have fit:=Nat.mul_le_mul_right L older;rw [Nat.succ_mul] at fit;omega

theorem values {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A) (base n L u:ℕ) (f:ℕ→List Row) (vals:ℕ→A)
    (inside:u < L) (shape:∀j < n,(f j).length=L)
    (each:∀j < n,∀b:ℕ→A,(∀i < base,b i=bank i) → run W x (base+j*L) (f j) b (base+j*L+u)=vals j):
    ∀j < n,run W x base (list f n) bank (base+j*L+u)=vals j:=by
  induction n with
  | zero=>intro j h;omega
  | succ n ih=>
    intro j hj;have geom:=fun k hk=>shape k (Nat.lt_succ_of_lt (b:=n) hk)
    rw [next,run_append,length_ f n L geom]
    let b:=run W x base (list f n) bank
    by_cases same:j=n
    · subst j;exact each n (Nat.lt_succ_self n) b (earlier W x bank base (list f n))
    · have older:j<n:=by omega
      exact (earlier W x b (base+n*L) (f n) _ (behind older inside base)).trans
        (ih geom (fun k h=>each k (Nat.lt_succ_of_lt h)) j older)

theorem checked (B W m base n L:ℕ) (f:ℕ→List Row) (shape:∀j < n,(f j).length=L)
    (each:∀j < n,Checked B W m (base+j*L) (f j)):Checked B W m base (list f n):=by
  induction n with
  | zero=>trivial
  | succ n ih=>
    have geom:=fun k hk=>shape k (Nat.lt_succ_of_lt (b:=n) hk)
    rw [next];apply (ih geom (fun k h=>each k (Nat.lt_succ_of_lt h))).append
    rw [length_ f n L geom];exact each n (Nat.lt_succ_self _)
end Paper7.MainUniform.JetCompilation.Rectangle
#print axioms Paper7.MainUniform.JetCompilation.Rectangle.values
#print axioms Paper7.MainUniform.JetCompilation.Rectangle.checked
