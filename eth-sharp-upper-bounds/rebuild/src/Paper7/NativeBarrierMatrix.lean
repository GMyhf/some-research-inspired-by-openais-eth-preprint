import Paper7.AlgebraCanonicalRanks

/-! The unscaled completed-register matrix. Its first Smith value is
one; every other value dies exactly at precision 2h+1. Independent
row and column signs preserve the least actual factorization width. -/
namespace Paper7.NativeBarrier
open AlgebraCapacity Filtered CanonicalLift
open scoped BigOperators Matrix
variable {R K : Type*} [CommRing R] [Field K]

def precision (h:ℕ):ℕ:=2*h+1
def register (R:Type*) [CommRing R] (h:ℕ):Matrix (Fin (q h)) (Fin (q h)) R:=cyclic R (q h)

theorem register_smith (φ:R→+*K) (two:(2:K)=0) (detect:∀x,φ x≠0→IsUnit x) (h:ℕ):
    ∃t:RectSmith (register R h),∃e:Fin t.k≃Fin (q h),
      ∀i,t.weight i=if (e i).val=0 then 1 else -(2:R)^precision h:=by
  have positive:0<q h:=Nat.two_pow_pos h
  have raw (N:ℕ) (pos:0<N):∃t:RectSmith (cyclic R N),∃e:Fin t.k≃Fin N,
      ∀i,t.weight i=if (e i).val=0 then 1 else -(2*(N:R)*(N:R)):=by
    cases N with
    | zero=>omega
    | succ n=>
      have original:=cyclic_smith φ two detect n 1
      have same:scaled R (n+1) 1=cyclic R (n+1):=by ext i j;simp [scaled]
      rw [same] at original
      obtain ⟨t,e,w⟩:=original
      refine ⟨t,e,fun i=>?_⟩
      have zero:(e i=0)↔(e i).val=0:=Fin.ext_iff
      simpa only [zero,one_mul] using w i
  obtain ⟨t,e,w⟩:=raw (q h) positive
  refine ⟨t,e,fun i=>?_⟩
  have power:2*(q h:R)*(q h:R)=(2:R)^precision h:=by
    simp only [q,Nat.cast_pow,Nat.cast_ofNat,precision,show 2*h=h+h by omega,pow_succ,pow_add]
    ring
  simpa only [power] using w i

noncomputable def registerWidth (h p:ℕ):ℕ:=if precision h<p then q h else 1

theorem register_rank {p:ℕ} (w:CoefficientWord R K p) (h:ℕ):
    IsLeast {k|Factors (register R h) k} (registerWidth h p):=by
  classical
  obtain ⟨t,e,weights⟩:=register_smith w.red (coefficient_two w) (coefficient_detect w) h
  letI:=principal_of_field_quotient 2 w.red w.onto w.kernel p w.truncates
  have diagonal:=diagonal_least w.red (coefficient_detect w) t.weight
  have same:{k|Factors (register R h) k}={k|Factors (Matrix.diagonal t.weight) k}:=by
    ext k
    exact (congrArg (fun A=>Factors A k) t.full_decomposition).to_iff.trans
      (factors_split_iff _ _ _ _ t.outer_left_inverse t.inner_right_inverse _)
  rw [same]
  convert diagonal using 1
  have nonzero:∀i,t.weight i≠0↔(e i).val=0∨precision h<p:=by
    intro i
    rw [weights]
    by_cases z:(e i).val=0
    · have one:(1:R)≠0:=by intro no;have eq:=congrArg w.red no;simp at eq
      simp [z,one]
    · simp [z,coefficient_visible w]
  have card:Nat.card {i//t.weight i≠0}=Nat.card {i:Fin (q h)//i.val=0∨precision h<p}:=
    Nat.card_congr (e.subtypeEquiv nonzero)
  rw [card]
  by_cases more:precision h<p
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _=>Or.inr more))]
    simp [registerWidth,more]
  · have equiv:{i:Fin (q h)//i.val=0∨precision h<p}≃Unit:=
      {toFun:=fun _=>(),invFun:=fun _=>⟨⟨0,Nat.two_pow_pos h⟩,Or.inl rfl⟩,
       left_inv:=fun i=>Subtype.ext (Fin.ext ((i.2.resolve_right more).symm)),
       right_inv:=fun _=>rfl}
    rw [Nat.card_congr equiv]
    simp [registerWidth,more]

def signed {n:ℕ} (A:Matrix (Fin n) (Fin n) R) (left right:Fin n→R):Matrix (Fin n) (Fin n) R:=
  fun i j=>left i*A i j*right j

theorem signed_factors {n k:ℕ} (A:Matrix (Fin n) (Fin n) R) (left right:Fin n→R)
    (ll:∀i,left i*left i=1) (rr:∀i,right i*right i=1):
    Factors (signed A left right) k↔Factors A k:=by
  have lm:Matrix.diagonal left*Matrix.diagonal left=1:=by
    rw [Matrix.diagonal_mul_diagonal];ext i j
    by_cases eq:i=j <;> simp [eq,ll,Matrix.one_apply]
  have rm:Matrix.diagonal right*Matrix.diagonal right=1:=by
    rw [Matrix.diagonal_mul_diagonal];ext i j
    by_cases eq:i=j <;> simp [eq,rr,Matrix.one_apply]
  have form:signed A left right=Matrix.diagonal left*A*Matrix.diagonal right:=by
    ext i j;simp [signed,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [form]
  exact factors_split_iff _ _ _ _ lm rm A

theorem signed_rank {p:ℕ} (w:CoefficientWord R K p) (h:ℕ) (left right:Fin (q h)→R)
    (ll:∀i,left i*left i=1) (rr:∀i,right i*right i=1):
    IsLeast {k|Factors (signed (register R h) left right) k} (registerWidth h p):=by
  have same:{k|Factors (signed (register R h) left right) k}={k|Factors (register R h) k}:=by
    ext k;exact signed_factors _ _ _ ll rr
  rw [same];exact register_rank w h

theorem register_jump (h:ℕ):registerWidth h (precision h)=1∧
    ∀p,precision h<p → registerWidth h p=q h:=by
  constructor
  · simp [registerWidth]
  · intro p hp;simp [registerWidth,hp]

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.register_rank
#print axioms Paper7.NativeBarrier.signed_rank
