import SharpFlowerLocalPolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

/-- A nonnegative integer polynomial expression in the physically visible
input length. This is an analytical certificate, never machine input. -/
inductive ResourcePoly
  | constant (n : ℕ)
  | len
  | plus (f g : ResourcePoly)
  | times (f g : ResourcePoly)
  | power (f : ResourcePoly) (n : ℕ)
  deriving Inhabited

namespace ResourcePoly
def eval (S : ℕ) : ResourcePoly→ℕ
  | .constant c=>c
  | .len=>S
  | .plus f g=>eval S f+eval S g
  | .times f g=>eval S f*eval S g
  | .power f k=>(eval S f)^k

def comp (g : ResourcePoly) : ResourcePoly→ResourcePoly
  | .constant c=>.constant c
  | .len=>g
  | .plus p q=>.plus (comp g p) (comp g q)
  | .times p q=>.times (comp g p) (comp g q)
  | .power f k=>.power (comp g f) k

theorem eval_comp (f g : ResourcePoly) (S : ℕ) :
    eval S (comp g f)=eval (eval S g) f := by
  induction f <;> simp [eval, comp, *]

theorem mono (f : ResourcePoly) {S T : ℕ} (h : S≤T) :
    eval S f≤eval T f := by
  induction f with
  | constant c => rfl
  | len => exact h
  | plus p q hp hq => exact Nat.add_le_add hp hq
  | times p q hp hq => exact Nat.mul_le_mul hp hq
  | power p k hp => exact Nat.pow_le_pow_left hp k

theorem polynomial (f : ResourcePoly) :
    ∃ A a : ℕ, ∀ S≥1, eval S f≤A*S^a := by
  induction f with
  | constant c =>
    exact ⟨c,0,fun S _=>by simp [eval]⟩
  | len =>
    exact ⟨1,1,fun S _=>by simp [eval]⟩
  | plus p q hp hq =>
    obtain ⟨A,a,h₁⟩:=hp
    obtain ⟨B,b,h₂⟩:=hq
    refine ⟨A+B,max a b,fun S hS=>?_⟩
    have la := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hS (le_max_left a b))
    have lb := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hS (le_max_right a b))
    change eval S p+eval S q≤_
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h₁ S hS).trans la) ((h₂ S hS).trans lb)
  | times p q hp hq =>
    obtain ⟨A,a,h₁⟩:=hp
    obtain ⟨B,b,h₂⟩:=hq
    refine ⟨A*B,a+b,fun S hS=>?_⟩
    change eval S p*eval S q≤_
    calc
      _ ≤ (A*S^a)*(B*S^b) := Nat.mul_le_mul (h₁ S hS) (h₂ S hS)
      _ = _ := by rw [pow_add];ring
  | power p k hp =>
    obtain ⟨A,a,h⟩:=hp
    refine ⟨A^k,a*k,fun S hS=>?_⟩
    change (eval S p)^k≤_
    calc
      _ ≤ (A*S^a)^k := Nat.pow_le_pow_left (h S hS) k
      _ = _ := by rw [mul_pow,pow_mul]
end ResourcePoly

/-- A true same-run ordinary polynomial transduction, not a statement
about Lean reduction time or a supplied precomputed result. -/
structure PolyRoutine (α : Type) (src dst : α→Word) where
  program : Routine
  cap : ResourcePoly
  runs : ∀ x : α, ∃ t≤cap.eval ((src x).length+1), ∃ W≤cap.eval ((src x).length+1),
    program.takes (src x) (dst x) t W

namespace PolyRoutine

def reindex {α β : Type} {p q : α→Word} (L : PolyRoutine α p q) (f : β→α) :
    PolyRoutine β (p ∘ f) (q ∘ f) :=
  ⟨L.program,L.cap,fun x=>L.runs (f x)⟩

theorem of_prints {α : Type} {p q : α→Word} (prog : Prints p q) :
    Nonempty (PolyRoutine α p q) := by
  obtain ⟨D,d,A,a,run_⟩:=prog.returns
  refine ⟨⟨⟨D,d⟩,.times (.constant A) (.power .len a),?_⟩⟩
  intro x
  obtain ⟨t,ht,ret⟩:=run_ x
  exact ⟨t,ht,t,ht,ret⟩

/-- Bounded same-run callback with retained source. The two intermediate
length bounds account for real request and reply framing, separately
from the called machine's bound on actual head positions. -/
theorem of_callback {α : Type} {src req reply dst : α→Word}
    (send : Prints src req) (get : Prints (fun x=>pair (reply x) (src x)) dst)
    (D : PolyRoutine α req reply) (prompt answer : ResourcePoly)
    (pq : ∀ x, (req x).length+1≤prompt.eval ((src x).length+1))
    (rs : ∀ x, (reply x).length≤answer.eval ((src x).length+1)) :
    Nonempty (PolyRoutine α src dst) := by
  obtain ⟨C,c,A,a,work⟩ := callback send get D.program.device D.program.out
  let overhead := ResourcePoly.times (.constant A) (.power (.plus .len answer) a)
  refine ⟨⟨⟨C,c⟩,.plus overhead (ResourcePoly.comp prompt D.cap),?_⟩⟩
  intro x
  let S:=(src x).length+1
  let H:=A*((src x).length+(reply x).length+1)^a
  have hr : H≤overhead.eval S := by
    change H≤A*(S+answer.eval S)^a
    have h := rs x
    have b : (src x).length+(reply x).length+1≤S+answer.eval S := by unfold S;omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
  obtain ⟨t,ht,W,hW,ret⟩:=D.runs x
  obtain ⟨u,hu,done_⟩:=work x t W ret
  have grow := D.cap.mono (pq x)
  refine ⟨u,?_,H+W,?_,done_⟩
  · change u≤H+t at hu
    simp only [ResourcePoly.eval,ResourcePoly.eval_comp]
    exact hu.trans (Nat.add_le_add hr (ht.trans grow))
  · simp only [ResourcePoly.eval,ResourcePoly.eval_comp]
    exact Nat.add_le_add hr (hW.trans grow)

theorem recorded {α : Type} {p q : α→Word} (K : PolyRoutine α p q) :
    ∃ A a : ℕ, ∀ x : α, ∃ t≤A*((p x).length+1)^a, ∃ W≤A*((p x).length+1)^a,
      K.program.takes (p x) (q x) t W := by
  obtain ⟨A,a,h⟩ := K.cap.polynomial
  refine ⟨A,a,fun x=>?_⟩
  obtain ⟨t,ht,W,hW,r⟩:=K.runs x
  have cap := h ((p x).length+1) (by omega)
  exact ⟨t,ht.trans cap,W,hW.trans cap,r⟩

/-- Sequentially compose actual FileCalls, propagate every-prefix space
as maximum, and pay the fixed reset/jump. The output-length hypothesis is
separate from and not implied by the two assumed cost certificates. -/
def comp {α : Type} {p q r : α→Word} (inter : ResourcePoly)
    (bound : ∀ x, (q x).length+1≤ inter.eval ((p x).length+1))
    (L : PolyRoutine α p q) (R : PolyRoutine α q r) : PolyRoutine α p r where
  program := ⟨call L.program.device L.program.out R.program.device,slot L.program.out R.program.out⟩
  cap := .plus (.plus L.cap (.constant 1)) (ResourcePoly.comp inter R.cap)
  runs := by
    intro x
    obtain ⟨s,hs,V,hV,ret⟩ := L.runs x
    obtain ⟨t,ht,W,hW,ans⟩ := R.runs x
    obtain ⟨u,hu,done_⟩ := FileCall.executed L.program.device L.program.out
      R.program.device R.program.out _ _ _ s t _ _ ret ans
    have right := R.cap.mono (bound x)
    have ht' := ht.trans right
    have hW' := hW.trans right
    refine ⟨u,?_,max V W,?_,done_⟩
    · change u≤s+1+t at hu
      simp only [ResourcePoly.eval,ResourcePoly.eval_comp]
      omega
    · simp only [ResourcePoly.eval,ResourcePoly.eval_comp]
      exact max_le (by omega) (by omega)

/-- Route through one physically printed bit, not a logical test granted
for free. Each branch program is fixed even if its semantic case is empty. -/
theorem of_marked {α : Type} {src dst : α→Word} (tag : α→Bool)
    (marker : Prints src (fun x=>tag x::src x))
    (yes : PolyRoutine {x : α // tag x=true} (fun x=>src x.val) (fun x=>dst x.val))
    (no : PolyRoutine {x : α // tag x=false} (fun x=>src x.val) (fun x=>dst x.val)) :
    Nonempty (PolyRoutine α src dst) := by
  obtain ⟨D,B,b,pick⟩:=marked no.program yes.program
  obtain ⟨E,e,C,c,boot⟩:=forward marker D.device D.out
  let cap := ResourcePoly.plus
    (.plus (.times (.constant C) (.power .len c)) (.constant 1))
    (.plus (.times (.constant B) (.power .len b)) (.plus yes.cap no.cap))
  refine ⟨⟨⟨E,e⟩,cap,?_⟩⟩
  intro x
  let S:=(src x).length+1
  let R:=yes.cap.eval S+no.cap.eval S
  have run_ : ∃ t≤R, ∃ W≤R,
      (if tag x then yes.program else no.program).takes (src x) (dst x) t W := by
    cases h:tag x with
    | false =>
      obtain ⟨t,ht,W,hW,ret⟩:=no.runs ⟨x,h⟩
      rw [if_neg (by simp)]
      exact ⟨t,ht.trans (Nat.le_add_left _ _),W,hW.trans (Nat.le_add_left _ _),ret⟩
    | true =>
      obtain ⟨t,ht,W,hW,ret⟩:=yes.runs ⟨x,h⟩
      rw [if_pos rfl]
      exact ⟨t,ht.trans (Nat.le_add_right _ _),W,hW.trans (Nat.le_add_right _ _),ret⟩
  obtain ⟨t,ht,W,hW,ret⟩:=run_
  obtain ⟨u,hu,got⟩:=pick (tag x) (src x) (dst x) t W ret
  obtain ⟨v,hv,done_⟩:=boot x (Fields.word (dst x)) u _ got
  change u≤B*S^b+t at hu
  change v≤C*S^c+1+u at hv
  refine ⟨v,?_,max (C*S^c) (B*S^b+W),?_,done_⟩
  · change v≤(C*S^c+1)+(B*S^b+R)
    omega
  · change max (C*S^c) (B*S^b+W)≤(C*S^c+1)+(B*S^b+R)
    exact max_le (by omega) (by omega)

end PolyRoutine
#print axioms PolyRoutine.of_marked
#print axioms PolyRoutine.of_callback
#print axioms PolyRoutine.comp
#print axioms ResourcePoly.polynomial
end ETHSharpOuter.SparseDfs.Flower
