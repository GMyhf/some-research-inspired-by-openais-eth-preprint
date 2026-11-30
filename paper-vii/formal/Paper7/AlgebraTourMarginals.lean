import Paper7.AlgebraExactCompletion

/-! Single and ordered-pair arc probabilities in a uniform directed
Hamiltonian cycle, including conflicts and a forbidden two-cycle. -/

namespace Paper7.TourMarginals
open Equiv Equiv.Perm Finset CycleCompletion MainAverage
open scoped Classical BigOperators
variable {X:Type} [Fintype X] [DecidableEq X]

theorem exists_arc (h:2≤Fintype.card X) (v w:X) (ne:v≠w) :
    ∃f:Spanning X,f.val v=w := by
  have y:0<Fintype.card (Except v):=by rw [except_size];omega
  have pos:0<Fintype.card (Spanning (Except v)):=by rw [count_spanning y];exact Nat.factorial_pos _
  obtain ⟨g⟩:=Fintype.card_pos_iff.mp pos
  obtain ⟨f,ef⟩:=(remove_bijective v h).surjective (⟨w,ne.symm⟩,g)
  exact ⟨f,congrArg (fun z:Except v×Spanning (Except v)=>z.1.val) ef⟩

abbrev Arc (X:Type):={e:X×X // e.1≠e.2}
def hit (c:Spanning X) (e:Arc X) := c.val e.val.1=e.val.2
def Compatible (e g:Arc X) := e.val.1≠g.val.1 ∧ e.val.2≠g.val.2 ∧ ¬(e.val.1=g.val.2 ∧ e.val.2=g.val.1)

theorem two_feasible (large:3≤Fintype.card X) {e g:Arc X} (h:Compatible e g) :
    ∃f:Spanning X,hit f e ∧ hit f g := by
  obtain ⟨tail,head,rev⟩:=h
  let z:=swap e.val.1 e.val.2 g.val.2
  have nz:z≠e.val.1:=by
    intro eq;apply head
    have w:swap e.val.1 e.val.2 e.val.2=swap e.val.1 e.val.2 g.val.2:=by rw [swap_apply_right];exact eq.symm
    exact (swap ..).injective w
  let u:Except e.val.1:=⟨g.val.1,tail.symm⟩
  let w:Except e.val.1:=⟨z,nz⟩
  have uw:u≠w:=by
    intro eq
    have same:g.val.1=z:=congrArg Subtype.val eq
    by_cases cv:g.val.2=e.val.1
    · dsimp [z] at same;rw [cv,swap_apply_left] at same;exact rev ⟨cv.symm,same.symm⟩
    · dsimp [z] at same;rw [swap_apply_of_ne_of_ne cv head.symm] at same;exact g.property same
  obtain ⟨p,hp⟩:=exists_arc (X:=Except e.val.1) (by rw [except_size];omega) u w uw
  have size:2≤Fintype.card X:=by omega
  obtain ⟨f,both⟩:=(remove_bijective e.val.1 size).surjective (⟨e.val.2,e.property.symm⟩,p)
  have f1:f.val e.val.1=e.val.2:=congrArg (fun z:Except e.val.1×Spanning (Except e.val.1)=>z.1.val) both
  have f2:=congrArg (fun z:Except e.val.1×Spanning (Except e.val.1)=>(z.2.val u).val) both
  change swap e.val.1 (f.val e.val.1) (f.val g.val.1)=(p.val u).val at f2
  rw [f1,hp] at f2
  exact ⟨f,f1,(swap ..).injective f2⟩

omit [DecidableEq X] in
theorem two_necessary (large:3≤Fintype.card X) {e g:Arc X} (ne:e≠g)
    {f:Spanning X} (fe:hit f e) (fg:hit f g) : Compatible e g := by
  change f.val e.val.1=e.val.2 at fe
  change f.val g.val.1=g.val.2 at fg
  have tails:e.val.1≠g.val.1:=by
    intro ht;exact ne (Subtype.ext (Prod.ext ht (fe.symm.trans ((congrArg f.val ht).trans fg))))
  refine ⟨tails,fun eq=>tails (f.val.injective (fe.trans (eq.trans fg.symm))),?_⟩
  rintro ⟨back,nextArc⟩
  have hc:f.val.IsCycleOn (univ:Finset X):=by simpa using f.property
  have dv:=(hc.pow_apply_eq (mem_univ e.val.1) (n:=2)).mp (by rw [pow_two,Perm.mul_apply,fe,nextArc,fg,←back])
  rw [card_univ] at dv
  have := Nat.le_of_dvd (by decide:0<2) dv
  omega

theorem single_count (large:2≤Fintype.card X) (e:Arc X) :
    Fintype.card {f:Spanning X // hit f e}=(Fintype.card X-2).factorial := by
  classical
  let D:Finset X:={e.val.1}ᶜ
  let a:X→X:=fun _=>e.val.2
  have spec (f:Spanning X):hit f e↔∀x∉D,f.val x=a x:=by simp [hit,D,a]
  let eq:=Equiv.subtypeEquivRight spec
  obtain ⟨f,hf⟩:=exists_arc large _ _ e.property
  have sz:D.card=Fintype.card X-1 :=by unfold D;rw [card_compl,card_singleton]
  rw [Fintype.card_congr eq]
  exact (exact_count D a (by rw [sz];omega) ⟨⟨f,(spec f).mp hf⟩⟩).trans (by rw [sz,Nat.sub_sub])

theorem joint_count (large:3≤Fintype.card X) (e g:Arc X) (neq:e≠g) :
    Fintype.card {f:Spanning X // hit f e ∧ hit f g}=
      if Compatible e g then (Fintype.card X-3).factorial else 0 := by
  classical
  split
  · next h=>
    let D:Finset X:={e.val.1,g.val.1}ᶜ
    let a (x:X):=if x=e.val.1 then e.val.2 else g.val.2
    have spec (f:Spanning X):hit f e ∧hit f g ↔ ∀x∉D,f.val x=a x:=by
      simp only [D,mem_compl,mem_insert,mem_singleton,not_not,forall_eq_or_imp,forall_eq,a,if_true,if_neg h.1.symm,hit]
    let eq:=Equiv.subtypeEquivRight spec
    obtain ⟨f,hf⟩:=two_feasible large h
    have sz:D.card=Fintype.card X-2:=by unfold D;rw [card_compl,card_pair h.1]
    rw [Fintype.card_congr eq]
    exact (exact_count D a (by rw [sz];omega) ⟨⟨f,(spec f).mp hf⟩⟩).trans (by rw [sz,Nat.sub_sub])
  · next h=>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun f=>h (two_necessary large neq f.property.1 f.property.2)⟩

noncomputable def bit (f:Spanning X) (e:Arc X) : ℚ:=indicator (hit f e)

theorem one_probability {N:ℕ} (size:Fintype.card X=N+3) (e:Arc X) :
    mean (fun f:Spanning X=>bit f e)=1/(N+2:ℕ) := by
  unfold bit
  rw [mean,sum_indicator_card,single_count (by omega),count_spanning (by omega),size]
  rw [show N+3-2=N+1 by omega,show N+3-1=N+2 by omega]
  rw [Nat.factorial_succ (N+1),Nat.cast_mul]
  have nz: ((N+1).factorial:ℚ)≠0:=by positivity
  have np: ((N+2:ℕ):ℚ)≠0:=by positivity
  field_simp

theorem pair_probability {N:ℕ} (size:Fintype.card X=N+3) (e g:Arc X) (ne:e≠g) :
    mean (fun f:Spanning X=>bit f e*bit f g)=
      if Compatible e g then 1/(((N+2:ℕ):ℚ)*(N+1:ℕ)) else 0 := by
  have be (f:Spanning X):bit f e*bit f g=indicator (hit f e ∧hit f g):=by
    unfold bit indicator;by_cases a:hit f e <;> by_cases b:hit f g <;> simp [a,b]
  simp_rw [be]
  rw [mean,sum_indicator_card,joint_count (by omega) e g ne,count_spanning (by omega),size]
  split
  · rw [show N+3-3=N by omega,show N+3-1=N+2 by omega]
    change (N.factorial:ℚ)/(N+2).factorial=1/(↑(N+2)*↑(N+1))
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
    have nz:(N.factorial:ℚ)≠0:=by positivity
    have np:((N+2:ℕ):ℚ)≠0:=by positivity
    have nq:((N+1:ℕ):ℚ)≠0:=by positivity
    field_simp
  · simp

#print axioms two_feasible
#print axioms two_necessary
#print axioms single_count
#print axioms joint_count
#print axioms one_probability
#print axioms pair_probability
end Paper7.TourMarginals
