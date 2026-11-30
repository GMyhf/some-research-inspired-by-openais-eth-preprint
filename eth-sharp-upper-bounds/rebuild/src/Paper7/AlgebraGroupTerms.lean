import Paper7.AlgebraPhysicalCells

/-! A scalar entrance is a product of the functions of its real
symbol owners. Choosing whole groups provides the two arbitrary
functions needed by the simultaneous signed-price theorem. -/

namespace Paper7.GroupTerms
open CopyCuts Finset HeavyWords CellOwnership SourceUnions
open scoped Classical BigOperators
variable {N K₀:ℕ} {Q T F:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype T] [Field F]
variable (A:Q→Type) [∀q,Fintype (A q)] [∀q,DecidableEq (A q)] (f:(q:Q)→Port N K₀→A q)

structure Local (A:Q→Type) (f:(q:Q)→Port N K₀→A q) (F:Type) where
  coordinate:Q
  scale:F
  group:(a:A coordinate)→({p:Port N K₀ // f coordinate p=a}→Bool)→F

def value (t:Local A f F) (x:Port N K₀→Bool):F:=
  t.scale*∏a,t.group a (fun p=>x p.val)

def cut (U:(q:Q)→Finset (A q)) (q:Q) (p:Port N K₀):Bool:=decide (f q p∈U q)

def separate (U:(q:Q)→Finset (A q)) (t:Local A f F):CopyCuts.Term (cut A f U) F where
  atCut:=t.coordinate
  scale:=t.scale
  yes x:=∏a∈U t.coordinate,if h:a∈U t.coordinate then t.group a
    (fun p=>x ⟨p.val,decide_eq_true (by rw [p.property];exact h)⟩) else 1
  no x:=∏a∈(U t.coordinate)ᶜ,if h:a∉U t.coordinate then t.group a
    (fun p=>x ⟨p.val,decide_eq_false (by rw [p.property];exact h)⟩) else 1

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem exact (U:(q:Q)→Finset (A q)) (t:Local A f F) (x:Port N K₀→Bool):
    CopyCuts.work _ (separate A f U t) x=value A f t x:=by
  unfold CopyCuts.work value
  simp only [separate,mul_assoc]
  apply congrArg (t.scale*·)
  let z:=fun a=>t.group a (fun p=>x p.val)
  calc
    _=(∏a∈U t.coordinate,z a)*(∏a∈(U t.coordinate)ᶜ,z a):=by
      apply congrArg₂ (·*·)
      · apply prod_congr rfl;intro a ha;rw [dif_pos ha]
      · apply prod_congr rfl;intro a ha;rw [dif_pos (mem_compl.mp ha)]
    _=_:=prod_mul_prod_compl _ _

variable {R L:Type} [CommRing R] [Field L]
theorem frontier [Nonempty (Fin K₀)] (root:Fin N) (non:Nonempty (Port N K₀))
    (cap:∀q a,10*SourceUnions.size (f q) a≤9*Fintype.card (Port N K₀))
    (copyRoom:100*Fintype.card Q≤N*(N-1)) (k d:ℕ) (blocks:1000*(4*k+2)≤N)
    (width:2*d*Fintype.card Q+Nat.clog 2 (Fintype.card Q)≤k/16384)
    (rounding:Fintype.card Q*k≤d^2)
    (φ:R→+*F) (ψ:R→+*L) (inj:Function.Injective φ) (two:(2:L)=0)
    (O:(Port N K₀→Bool)→R) (parity:∀x,ψ (O x)=(countCNF root x:L))
    (terms:T→Local A f F) (sum:∀x,φ (O x)=∑t,value A f (terms t) x):
    2^d≤Fintype.card T:=by
  letI:=non
  obtain ⟨U,both⟩:=SourceUnions.all_groups A f cap
  apply CopyCuts.frontier root (cut A f U) (fun q=>(both q).1) (fun q=>(both q).2) copyRoom k d blocks width rounding φ ψ inj two O parity
    (fun j=>separate A f U (terms j))
  intro x;rw [sum];exact Finset.sum_congr rfl (fun j _=>(exact A f U (terms j) x).symm)

#print axioms exact
#print axioms frontier
end Paper7.GroupTerms
