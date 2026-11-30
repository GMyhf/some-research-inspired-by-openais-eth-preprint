import Paper7.AlgebraCommonBias
import Paper7.AlgebraCoordinateMass
import Paper7.AlgebraPairBias

/-! From physical marginals of full owner words to balanced unions of
whole source symbols and one shared route-specific bias. -/

namespace Paper7.RouteBias
open Finset MainAverage WordMoments SourceUnions HeavyWords
open scoped Classical BigOperators
variable {E A B:Type} [Fintype E] [Nonempty E] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] {u v:ℕ}

def color (word:E→Word u A) (U:Fin (u+1)→Finset A) (i:Fin (u+1)) (e:E):Bool:=decide (word e i∈U i)

omit [Nonempty A] in
theorem balance (f:E→A) (cap:∀a,10*size f a≤9*Fintype.card E):
    ∃U:Finset A,(1:ℚ)/10≤mean (fun e=>one (decide (f e∈U))) ∧ mean (fun e=>one (decide (f e∈U)))≤9/10:=by
  classical
  have tot:(∑a,size f a)=Fintype.card E:=by rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma];rfl
  obtain ⟨U,l,h⟩:=union_of_counts (size f) _ Fintype.card_pos tot cap
  have eq:(∑e,one (decide (f e∈U)))=(↑(∑a∈U,size f a):ℚ):=by
    rw [←joint,←sum_indicator_card]
    apply sum_congr rfl;intro e _;by_cases he:f e∈U <;> simp [indicator,one,he]
  refine ⟨U,?_⟩;unfold mean;rw [eq]
  have pos:(0:ℚ)<Fintype.card E:=by exact_mod_cast Fintype.card_pos
  have l':(Fintype.card E:ℚ)≤10*↑(∑a∈U,size f a):=by exact_mod_cast l
  have h':(10:ℚ)*↑(∑a∈U,size f a)≤9*Fintype.card E:=by exact_mod_cast h
  constructor
  · apply (le_div_iff₀ pos).mpr;linarith only [l']
  · apply (div_le_iff₀ pos).mpr;linarith only [h']

theorem groups (word:E→Word u A) (C:ℕ)
    (cap:∀w,Fintype.card A^(u+1)*size word w≤C*Fintype.card E)
    (many:10*C≤9*Fintype.card A):
    ∃U:Fin (u+1)→Finset A,∀i,(1:ℚ)/10≤mean (fun e=>one (color word U i e)) ∧ mean (fun e=>one (color word U i e))≤9/10:=by
  have lim(i:Fin (u+1))(a:A):10*size (fun e=>word e i) a≤9*Fintype.card E:=by
    have h:=CoordinateMass.coordinate word _ cap i a
    have z:=Nat.mul_le_mul_left 10 h
    have w:=Nat.mul_le_mul_right (Fintype.card E) many
    apply Nat.le_of_mul_le_mul_left (c:=Fintype.card A) _ Fintype.card_pos
    calc
      _=10*(Fintype.card A*size (fun e=>word e i) a):=by ring
      _≤(10*C)*Fintype.card E:=z.trans_eq (by ring)
      _≤(9*Fintype.card A)*Fintype.card E:=w
      _=_:=by ring
  choose U h using fun i=>balance (fun e=>word e i) (lim i)
  exact ⟨U,h⟩

abbrev Coordinates (u v:ℕ):=Fin (u+1)⊕Fin (v+1)

def cut (x:E→Word u A) (y:E→Word v B) (U:Fin (u+1)→Finset A) (V:Fin (v+1)→Finset B) :
    Coordinates u v→E→Bool:=Sum.elim (color x U) (color y V)

def width {u v:ℕ}:Coordinates u v→ℕ:=Sum.elim (fun _=>u+1) (fun _=>v+1)

theorem joined (x:E→Word u A) (y:E→Word v B)
    (main:∀w,Fintype.card A^(u+1)*size x w≤19*Fintype.card E)
    (appendix:∀w,Fintype.card B^(v+1)*size y w≤38*Fintype.card E)
    (left:22≤Fintype.card A) (right:43≤Fintype.card B):
    ∃U:Fin (u+1)→Finset A,∃V:Fin (v+1)→Finset B,∃β:E→ℚ,(∀p,|β p|≤1) ∧ ∀q,
      3*CommonBias.scale (width q)/1600≤|mean (fun e=>β e*PairBias.centered (cut x y U V q) e)|:=by
  obtain ⟨U,bu⟩:=groups x 19 main (by omega)
  obtain ⟨V,bv⟩:=groups y 38 appendix (by omega)
  let L(i:Fin (u+1))(a:A):=decide (a∈U i)
  let R(j:Fin (v+1))(b:B):=decide (b∈V j)
  obtain ⟨β,bb,l,r⟩:=CommonBias.simultaneous x y L R
    (fun w=>by simp only [Fintype.card_fun,Fintype.card_fin];exact (main w).trans (by omega))
    (fun w=>by simpa only [Fintype.card_fun,Fintype.card_fin] using appendix w)
    (fun i=>(bu i).1) (fun i=>(bu i).2) (fun j=>(bv j).1) (fun j=>(bv j).2)
  refine ⟨U,V,β,bb,fun q=>?_⟩
  cases q with
  | inl i=>simpa only [Fintype.card_fin] using l i
  | inr j=>simpa only [Fintype.card_fin] using r j

#print axioms balance
#print axioms groups
#print axioms joined
end Paper7.RouteBias
