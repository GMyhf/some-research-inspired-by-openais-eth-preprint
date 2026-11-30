import Paper7.AlgebraPairBias

/-! Deterministic rounding of finite, block-dependent rational choices.
Each choice has several output coordinates; the same choice serves all of them. -/

namespace Paper7.VectorRounding
open Finset MainAverage
open scoped Classical BigOperators
variable {B Q O:Type} [Fintype B] [DecidableEq B] [Fintype Q] [Fintype O] [Nonempty O]

def expect (p:O→ℚ) (f:O→ℚ):ℚ:=∑x,p x*f x

theorem pick (p:O→ℚ) (pos:∀x,0≤p x) (mass:∑x,p x=1) (f:O→ℚ):∃x,f x≤expect p f:=by
  obtain ⟨o,_,h⟩:=univ.exists_min_image f univ_nonempty
  refine ⟨o,?_⟩
  calc
    f o=(∑x,p x)*f o:=by rw [mass,one_mul]
    _=∑x,p x*f o:=sum_mul ..
    _≤expect p f:=sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (h x hx) (pos x))

omit [Nonempty O] in
theorem one_step (p:O→ℚ) (pos:∀x,0≤p x) (mass:∑x,p x=1) (z:O→ℚ) (bound:∀x,|z x|≤1) (a:ℚ):
    expect p (fun x=>(a+(z x-expect p z))^2)≤a^2+1:=by
  let m:=expect p z
  have form(x:O):p x*(a+(z x-m))^2=p x*(a^2-2*a*m+m^2)+(2*a-2*m)*(p x*z x)+p x*(z x)^2:=by ring
  have cap:expect p (fun x=>(z x)^2)≤1:=by
    calc
      _≤∑x,p x*1:=sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left
        (by have h:|z x|^2≤(1:ℚ)^2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (bound x);simpa using h) (pos x))
      _=1:=by simpa using mass
  change (∑x,p x*(a+(z x-m))^2)≤_
  simp_rw [form];rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul]
  change _+(2*a-2*m)*m+expect p (fun x=>(z x)^2)≤_
  nlinarith only [cap,sq_nonneg m]

theorem all (p:B→O→ℚ) (pos:∀b x,0≤p b x) (mass:∀b,∑x,p b x=1) (z:Q→B→O→ℚ)
    (bound:∀q b x,|z q b x|≤1):
    ∃s:B→O,∀q,(∑b,(z q b (s b)-expect (p b) (z q b)))^2≤Fintype.card Q*Fintype.card B:=by
  classical
  let e(q:Q)(b:B)(x:O):=z q b x-expect (p b) (z q b)
  have go(T:Finset B):∃s:B→O,(∑q:Q,(∑b∈T,e q b (s b))^2)≤Fintype.card Q*T.card:=by
    induction T using Finset.induction_on with
    | empty=>exact ⟨fun _=>Classical.arbitrary O,by simp⟩
    | @insert b T hb ih=>
      obtain ⟨s,hs⟩:=ih
      let a(q:Q):=∑j∈T,e q j (s j)
      let score(x:O):=∑q,(a q+e q b x)^2
      obtain ⟨x,hx⟩:=pick (p b) (pos b) (mass b) score
      have mean:expect (p b) score≤(∑q,(a q)^2)+Fintype.card Q:=by
        calc
          _=∑q,expect (p b) (fun x=>(a q+e q b x)^2):=by unfold expect score;simp_rw [mul_sum];rw [sum_comm]
          _≤∑q,((a q)^2+1):=sum_le_sum (fun q _=>one_step _ (pos b) (mass b) (z q b) (bound q b) (a q))
          _=_:=by simp [sum_add_distrib]
      let s':=Function.update s b x
      have same(q:Q):(∑j∈insert b T,e q j (s' j))=a q+e q b x:=by
        rw [sum_insert hb,add_comm];apply congrArg₂ (·+·)
        · apply sum_congr rfl;intro j hj;rw [show s' j=s j from Function.update_of_ne (ne_of_mem_of_not_mem hj hb) ..]
        · simp [s']
      refine ⟨s',?_⟩;simp_rw [same];rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact (hx.trans mean).trans (add_le_add_right hs _)
  obtain ⟨s,h⟩:=go univ
  refine ⟨s,fun q=>?_⟩
  apply (single_le_sum (s:=univ) (f:=fun q=>(∑b,e q b (s b))^2) (fun _ _=>sq_nonneg _) (mem_univ q)).trans
  simpa only [card_univ] using h

#print axioms one_step
#print axioms all
end Paper7.VectorRounding
