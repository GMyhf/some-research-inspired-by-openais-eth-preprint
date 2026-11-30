import Paper7.FinitePrecisionMarkerBatch

/-! Forced disagreements on the *same* fixed marker batch, including
an out-of-range numerical column at either nonwrapped boundary. -/

namespace Paper7.MarkerBatch

open Finset FinitePrecision
open scoped BigOperators

variable {a:ℕ}

def Pins (x:Vec a) (Y:Batch a→Bit) : Prop :=
  ∀b g,ell x b g=0→Y (b,g)=sign g

def Equalities (y:Vec a) (C:Batch a→Bit) : Prop :=
  ∀b g,C (b,g)=C (b,g+u y)

def errors (Y C:Batch a→Bit) := ∑b:Vec a,∑g:Pkt a,indicator (Y (b,g)≠C (b,g))

theorem pin_pair {x y b:Vec a} (good:dot b (x+y)=1) {Y C:Batch a→Bit}
    (yp:Pins x Y) (cs:Equalities y C) (g:Pkt a) :
    indicator (ell x b g=0)≤ indicator (Y (b,g)≠C (b,g))+indicator (Y (b,g+u y)≠C (b,g+u y)) := by
  have hh : ell x b (g+u y)=ell x b g:=by rw [ell_shift,good,bit_double,add_zero]
  by_cases h:ell x b g=0
  · have opp : Y (b,g)≠Y (b,g+u y) := by
      rw [yp b g h,yp b (g+u y) (hh.trans h),sign_shift]
      intro eq
      exact one_ne_zero (add_eq_left.mp eq.symm)
    by_cases p:Y (b,g)=C (b,g)
    · have q:Y (b,g+u y)≠C (b,g+u y):=fun eq=>opp (p.trans ((cs b g).trans eq.symm))
      simp [indicator,h,p,q]
    · simp [indicator,h,p]
  · simp [indicator,h]

theorem errors_inside {x y:Vec a} (diff:x≠y) {Y C:Batch a→Bit}
    (yp:Pins x Y) (cs:Equalities y C) :
    (2^a)^2 ≤ 4*errors Y C := by
  classical
  let e (b:Vec a) := ∑g:Pkt a,indicator (Y (b,g)≠C (b,g))
  have one (b:Vec a) : 2^a*indicator (dot b (x+y)=1)≤2*e b := by
    by_cases h:dot b (x+y)=1
    · have le:=sum_le_sum (s:=(@univ (Pkt a) _)) (fun g _=>pin_pair h yp cs g)
      have tr:=Equiv.sum_comp (Equiv.addRight (u y)) (fun g=>indicator (Y (b,g)≠C (b,g)))
      change (∑g,indicator (Y (b,g+u y)≠C (b,g+u y)))=e b at tr
      rw [clause_count,sum_add_distrib,tr] at le
      simpa [h,indicator,two_mul,e] using le
    · simp [h,indicator]
  have h:=sum_le_sum (s:=(@univ (Vec a) _)) (fun b _=>one b)
  rw [←mul_sum,←mul_sum] at h
  have hh:=good_count diff
  change _≤4*∑b,e b
  calc
    _=2*(2^a*(∑b:Vec a,indicator (dot b (x+y)=1))) := by rw [←hh];ring
    _≤2*(2*∑b,e b) := Nat.mul_le_mul_left 2 h
    _=_ := by ring

theorem zeros_dot (b:Vec a) : 2^a≤2*∑v:Vec a,indicator (dot b v=0) := by
  by_cases zero:b=0
  · subst b
    simp [dot,indicator,ZMod.card]
  · obtain ⟨i,hi⟩:=positive_bit (x:=b) (y:=0) zero
    have hbi:b i=1:=by simpa using hi
    have h:=half (fun v:Vec a=>dot b v) (axis i) (fun v=>by
      dsimp only;rw [dot_add_right,dot_swap b (axis i),axis_dot,hbi])
    exact (by simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h.ge)

theorem errors_outside {x:Vec a} {Y:Batch a→Bit} (yp:Pins x Y) :
    (2^a)^2 ≤ 2*errors Y (fun _=>0) := by
  classical
  let e (b:Vec a) (f:Bit) := ∑v:Vec a,indicator (Y (b,(f,v))≠0)
  have one (b:Vec a) : 2^a≤2*(∑g:Pkt a,indicator (Y (b,g)≠0)) := by
    have base: (∑v:Vec a,indicator (dot b v=0))≤e b 0 := by
      apply sum_le_sum;intro v _
      by_cases h:dot b v=0
      · have p:=yp b (0,v) (by simp [ell,h])
        simp only [sign,sub_zero] at p
        simp [indicator,h,p]
      · simp [indicator,h]
    have row : e b 0≤∑f:Bit,e b f :=
      single_le_sum (fun j _=>Nat.zero_le (e b j)) (mem_univ (0:Bit))
    rw [Fintype.sum_prod_type]
    exact (zeros_dot b).trans (Nat.mul_le_mul_left 2 (base.trans row))
  have hs:=sum_le_sum (s:=(@univ (Vec a) _)) (fun b _=>one b)
  rw [←mul_sum] at hs
  simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,pow_two,errors] using hs

theorem batch_card : Fintype.card (Batch a)=2*(2^a)^2 := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  ring

/-- In every supported assignment, at least one eighth of the actual
rows disagree with the physical input spin. At the boundary a quarter do. -/
theorem inside_fraction {x y:Fin (2^a)} (diff:x≠y) {Y C:Batch a→Bit}
    (yp:Pins (encode x) Y) (cs:Equalities (encode y) C) :
    Fintype.card (Batch a)≤8*errors Y C := by
  have h:=errors_inside (fun e=>diff (encode_injective e)) yp cs
  rw [batch_card];omega

theorem outside_fraction {x:Fin (2^a)} {Y:Batch a→Bit} (yp:Pins (encode x) Y) :
    Fintype.card (Batch a)≤4*errors Y (fun _=>0) := by
  have h:=errors_outside yp
  rw [batch_card];omega

#print axioms inside_fraction
#print axioms outside_fraction

end Paper7.MarkerBatch
