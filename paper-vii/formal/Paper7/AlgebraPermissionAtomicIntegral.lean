import Paper7.AlgebraPermissionAtomicBits

/-! Integer-valued canonical lifts of Boolean ANFs. The XOR correction
has one further power of two for each additional selected monomial. -/
namespace Paper7.AtomicIntegral
open Finset AtomicSpan AtomicBits
variable {B:Type*} [DecidableEq B]
def bit (b:Bool):ℤ:=b.toNat
def form : List (Finset B)→Finset B→Bool
  | [],_=>false
  | s::l,x=>flag s x ^^ form l x

theorem form_append (l m:List (Finset B)) (x:Finset B):form (l++m) x=(form l x ^^ form m x):=by
  induction l with
  | nil=>simp [form]
  | cons s l ih=>simp [form,ih]

theorem finite {v:B→ℕ}{d:ℕ}{f:Finset B→Bool} (h:Span v d f):
    ∃l:List (Finset B),(∀s∈l,mass v s≤d) ∧ ∀x,form l x=f x:=by
  induction h with
  | zero=>exact ⟨[],by simp,fun _=>rfl⟩
  | term s hs=>exact ⟨[s],by simpa using hs,by simp [form]⟩
  | xor _ _ ea eb=>
    obtain ⟨l,hl,el⟩:=ea;obtain ⟨m,hm,em⟩:=eb
    exact ⟨l++m,fun s hs=>(List.mem_append.mp hs).elim (hl s) (hm s),fun x=>by rw [form_append,el,em]⟩

inductive Generated (v:B→ℕ):(Finset B→ℤ)→Prop
  | zero:Generated v (fun _=>0)
  | term (s:Finset B) (h:ℕ) (cost:mass v s≤2^h):Generated v (fun x=>(2:ℤ)^h*bit (flag s x))
  | add {f g}:Generated v f→Generated v g→Generated v (fun x=>f x+g x)
  | sub {f g}:Generated v f→Generated v g→Generated v (fun x=>f x-g x)

variable {v:B→ℕ}{d:ℕ}
theorem expand (l:List (Finset B)) (cap:∀u∈l,mass v u≤d) (s:Finset B) (h:ℕ)
    (room:mass v s+d≤2^h):
    Generated v (fun x=>(2:ℤ)^h*bit (flag s x)*bit (form l x)):=by
  induction l generalizing s h with
  | nil=>simpa [form,bit] using (Generated.zero (v:=v))
  | cons t l ih=>
    have ht:=cap t (by simp)
    have subcap:∀u∈l,mass v u≤d:=fun u hu=>cap u (by simp [hu])
    have st:mass v (s∪t)≤mass v s+d:=(mass_union s t).trans (Nat.add_le_add_left ht _)
    have big:mass v (s∪t)+d≤2^(h+1):=by rw [pow_succ];omega
    have main:=Generated.term (s∪t) h (st.trans room)
    have tail:=ih subcap s h room
    have overlap:=ih subcap (s∪t) (h+1) big
    convert (main.add tail).sub overlap using 1
    funext x;dsimp only
    rw [form,←flag_and,pow_succ]
    cases flag s x <;> cases flag t x <;> cases form l x <;> simp [bit]
    all_goals ring

theorem one_bit {f:Finset B→Bool} {t:ℕ} (hf:Span v (2^t) f):
    Generated v (fun x=>(2:ℤ)^t*bit (f x)):=by
  obtain ⟨l,hc,hf⟩:=finite hf
  simpa [mass,flag,bit,hf] using expand l hc ∅ t (by simp [mass])

theorem sum {J:Type*} (s:Finset J) (f:J→Finset B→ℤ) (hf:∀i∈s,Generated v (f i)):
    Generated v (fun x=>∑i∈s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (Generated.zero (v:=v))
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj=>hf j (by simp [hj])))

theorem representative {f:Finset B→ℕ} (p:ℕ) (bounds:∀x,f x<2^p) (hf:Regular v f):
    Generated v (fun x=>(f x:ℤ)):=by
  convert sum (range p) _ (fun j _=>one_bit (hf j)) using 1
  funext x
  have H:=congrArg (fun n:ℕ=>(n:ℤ)) ((window (f x) p).trans (Nat.mod_eq_of_lt (bounds x)))
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bit] using H.symm

#print axioms expand
#print axioms representative
end Paper7.AtomicIntegral
