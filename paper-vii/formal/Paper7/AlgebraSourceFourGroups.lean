import Paper7.AlgebraSourceFourPrice
import Paper7.AlgebraSourceFourDecision
import Paper7.AlgebraSourceFourSchedule
import Paper7.AlgebraGroupTerms

/-! Full-size random four-switch price for actual whole-group products.
The graph-size condition is explicit; logarithmically many cuts satisfy
it eventually by the independently proved schedule. -/
namespace Paper7.SourceFourGroups
open CopyCuts Finset HeavyWords CellOwnership SourceUnions GroupTerms
open scoped Classical BigOperators
variable {N K₀:ℕ} {Q T F:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype T] [Field F]
variable (A:Q→Type) [∀q,Fintype (A q)] [∀q,DecidableEq (A q)]
  (f:(q:Q)→Port N K₀→A q)
variable {R L:Type} [CommRing R] [Field L]

theorem original [Nonempty (Fin K₀)] (root:Fin N) (non:Nonempty (Port N K₀))
    (cap:∀q a,10*SourceUnions.size (f q) a≤9*Fintype.card (Port N K₀))
    (funds:16000000*(Fintype.card Q)^3≤N)
    (φ:R→+*F) (ψ:R→+*L) (inj:Function.Injective φ) (two:(2:L)=0)
    (O:(Port N K₀→Bool)→R) (parity:∀x,ψ (O x)=(countCNF root x:L))
    (terms:T→Local A f F) (sum:∀x,φ (O x)=∑t,value A f (terms t) x):
    2^(SourceFourSchedule.margin N (Fintype.card Q))≤Fintype.card T := by
  letI:=non
  obtain ⟨U,both⟩:=SourceUnions.all_groups A f cap
  obtain ⟨large,copy,sample,width,noise,_rate⟩:=SourceFourSchedule.ready Fintype.card_pos funds
  apply SourceFourPrice.frontier root large (cut A f U) (fun q=>(both q).1)
    (fun q=>(both q).2) copy sample _ width noise φ ψ inj two O parity
    (fun j=>separate A f U (terms j))
  intro x
  rw [sum]
  exact Finset.sum_congr rfl (fun j _=>(GroupTerms.exact A f U (terms j) x).symm)

theorem decision [Nonempty (Fin K₀)] (root:Fin N) (non:Nonempty (Port N K₀))
    (cap:∀q a,10*SourceUnions.size (f q) a≤9*Fintype.card (Port N K₀))
    (funds:16000000*(Fintype.card Q)^3≤N)
    (φ:R→+*F) (ψ:R→+*L) (inj:Function.Injective φ)
    (O:(Port N K₀→Bool)→R)
    (promise:∀x,countCNF root x≤1→ψ (O x)=(countCNF root x:L))
    (terms:T→Local A f F) (sum:∀x,φ (O x)=∑t,value A f (terms t) x):
    2^(SourceFourSchedule.margin N (Fintype.card Q))≤(N/4+1)*Fintype.card T := by
  letI:=non
  obtain ⟨U,both⟩:=SourceUnions.all_groups A f cap
  obtain ⟨large,copy,sample,width,noise,_rate⟩:=SourceFourSchedule.ready Fintype.card_pos funds
  apply SourceFourDecision.decision_frontier root large (cut A f U) (fun q=>(both q).1)
    (fun q=>(both q).2) copy sample _ width noise φ ψ inj O promise
    (fun j=>separate A f U (terms j))
  intro x
  rw [sum]
  exact Finset.sum_congr rfl (fun j _=>(GroupTerms.exact A f U (terms j) x).symm)

#print axioms original
#print axioms decision
end Paper7.SourceFourGroups
