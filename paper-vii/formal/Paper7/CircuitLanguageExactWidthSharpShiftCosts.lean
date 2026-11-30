import Paper7.CircuitLanguageExactWidthSharpShiftFormat
import Paper7.CircuitLanguageDecoderTape

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
open ReductionLanguages Relativized Counter

def Small {X : Type} (volume f : X→ℕ):Prop:=∃p : ℕ→ℕ,PolyBound p ∧ ∀x,f x≤p (volume x)

namespace Small
variable {X : Type} {vol f g : X→ℕ}
theorem constant (vol : X→ℕ) (k : ℕ):Small vol (fun _=>k):=⟨_,PolyBound.constant k,fun _=>le_rfl⟩
theorem identity (vol : X→ℕ):Small vol vol:=⟨_,PolyBound.identity,fun _=>le_rfl⟩
theorem dominated (h:Small vol g) (le:∀x,f x≤g x):Small vol f:=by
  obtain ⟨p,hp,F⟩:=h;exact ⟨p,hp,fun x=>(le x).trans (F x)⟩
theorem add (a:Small vol f) (b:Small vol g):Small vol (fun x=>f x+g x):=by
  obtain ⟨p,h,P⟩:=a;obtain ⟨q,k,Q⟩:=b;exact ⟨_,h.add k,fun x=>Nat.add_le_add (P x) (Q x)⟩
theorem mul (a:Small vol f) (b:Small vol g):Small vol (fun x=>f x*g x):=by
  obtain ⟨p,h,P⟩:=a;obtain ⟨q,k,Q⟩:=b;exact ⟨_,h.mul k,fun x=>Nat.mul_le_mul (P x) (Q x)⟩
theorem pow (a:Small vol f) (d : ℕ):Small vol (fun x=>(f x)^d):=by
  obtain ⟨p,h,P⟩:=a;exact ⟨_,h.pow d,fun x=>Nat.pow_le_pow_left (P x) d⟩
theorem tariff (a:Small vol f) (K d : ℕ):Small vol (fun x=>K*(f x+1)^d):=
  (constant vol K).mul ((a.add (constant vol 1)).pow d)
theorem bound (a:Small vol f):∃K d : ℕ,∀x,f x≤K*(vol x+1)^d:=by
  obtain ⟨_,⟨K,d,B⟩,F⟩:=a;exact ⟨K,d,fun x=>(F x).trans (B _)⟩
end Small

def Routed {X : Type} (vol E : X→ℕ) (src dst : X→Word):Prop:=
  ∃D : Decider,∃o : Fin D.k,∃p : X→ℕ,Small vol p ∧ ∀x,Decoder.At D o (Fields.word (src x)) (Fields.word (dst x)) (E x*p x)

namespace Routed
variable {X : Type} {vol E : X→ℕ} {s t u : X→Word}
theorem basic (pos:∀x,0<E x) (D : Decider) (o : Fin D.k) (f : X→ℕ) (small:Small vol f)
    (actual:∀x,Decoder.At D o (Fields.word (s x)) (Fields.word (t x)) (f x)):Routed vol E s t:=by
  refine ⟨D,o,f,small,?_⟩;intro x;obtain ⟨i,le,H⟩:=actual x;exact ⟨i,le.trans (Nat.le_mul_of_pos_left _ (pos x)),H⟩

theorem thenDo (pos:∀x,0<E x) (a:Routed vol E s t) (b:Routed vol E t u):Routed vol E s u:=by
  obtain ⟨D,i,p,h,A⟩:=a;obtain ⟨V,j,q,l,B⟩:=b
  refine ⟨call D i V,Preparation.slot i j,_,(h.add (Small.constant vol 1)).add l,?_⟩;intro x
  obtain ⟨n,le,run_⟩:=Decoder.thenAt (A x) (B x)
  change n≤E x*p x+1+E x*q x at le
  refine ⟨n,le.trans ?_,run_⟩
  change E x*p x+1+E x*q x≤E x*(p x+1+q x)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];have low:=pos x;omega

theorem packed (pos:∀x,0<E x) (a:Routed vol E s t) (short:Small vol (fun x=>(s x).length)) (len:Small vol (fun x=>(t x).length)):
    Routed vol E s (fun x=>Tagged.pairWord (t x) (s x)):=by
  obtain ⟨D,i,p,h,A⟩:=a
  let extra:=fun x=>5*(s x).length+5*(t x).length+13
  have room:Small vol extra:=(((Small.constant vol 5).mul short).add ((Small.constant vol 5).mul len)).add (Small.constant vol 13)
  refine ⟨PairMedia.pack D i,PairMedia.port D i,_,h.add room,?_⟩;intro x
  have call_:=Decoder.packed (A x)
  rw [Fields.bits_word,Fields.bits_word] at call_
  obtain ⟨n,le,run_⟩:=call_
  change n≤3*(s x).length+5+1+E x*p x+1+(5*(t x).length+2*(s x).length+6) at le
  refine ⟨n,?_,run_⟩
  change n≤E x*(p x+extra x)
  rw [Nat.mul_add]
  have paid:=Nat.le_mul_of_pos_left (extra x) (pos x)
  have total:n≤E x*p x+extra x:=by dsimp [extra];omega
  exact total.trans (Nat.add_le_add_left paid _)

theorem bound (a:Routed vol E s t):∃D : Decider,∃o : Fin D.k,∃K d : ℕ,∀x,
    Decoder.At D o (Fields.word (s x)) (Fields.word (t x)) (E x*(K*(vol x+1)^d)):=by
  obtain ⟨D,o,f,h,A⟩:=a;obtain ⟨K,d,cap⟩:=h.bound
  refine ⟨D,o,K,d,?_⟩;intro x;obtain ⟨i,le,H⟩:=A x
  exact ⟨i,le.trans (Nat.mul_le_mul_left _ (cap x)),H⟩
end Routed

theorem pair_length (a b : Word):(Tagged.pairWord a b).length=2*a.length+1+b.length:=by
  simp [Tagged.pairWord,Fields.unary];omega

theorem pair_small {X : Type} {vol : X→ℕ} {s t : X→Word} (left:Small vol (fun x=>(s x).length)) (right:Small vol (fun x=>(t x).length)):
    Small vol (fun x=>(Tagged.pairWord (s x) (t x)).length):=by
  simpa only [pair_length] using ((((Small.constant vol 2).mul left).add (Small.constant vol 1)).add right)

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.Routed.packed

