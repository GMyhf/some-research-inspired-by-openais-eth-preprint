import Paper7.DegreeThreeInitialHeader
import Paper7.NativeValueTotalFile

/-! Uniform variable-length reply collection also handles an empty
index interval by an actual source-size test. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.FiniteBatch
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open scoped Classical
attribute [local irreducible] Computes Prints

theorem positive {α:Type} {s:α→Word} {n:α→ℕ} (f:(x:α)→Fin (n x)→Word)
    (pos:∀x,0<n x) (count:Numbers.N s n)
    (body:Computes (key s (n:=n)) (fun z=>f z.1 z.2)):
    Computes s (fun x=>(List.ofFn (f x)).flatten):=by
  let xs:=fun (x:α) (j:ℕ)=>if h:j<n x then f x ⟨j,h⟩ else []
  have callback:Computes (key s (n:=n)) (fun z=>xs z.1 z.2.val):=body.congr
    (fun z=>by simp only [xs,dif_pos z.2.isLt])
  have h:=((copy s).computes.both count).then_ (Computes.batch s n xs pos callback)
  apply h.congr
  intro x
  change (List.range (n x)).flatMap (xs x)=(List.ofFn (f x)).flatten
  rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
  apply List.flatMap_congr
  intro j _
  simp only [xs,dif_pos j.isLt]

theorem original {α:Type} {s:α→Word} {n:α→ℕ} (f:(x:α)→Fin (n x)→Word)
    (count:Numbers.N s n) (body:Computes (key s (n:=n)) (fun z=>f z.1 z.2)):
    Computes s (fun x=>(List.ofFn (f x)).flatten):=by
  let Z:={x:α//n x=0}
  let P:={x:α//0<n x}
  let left:Z→α:=Subtype.val
  let right:P→α:=Subtype.val
  have flag:=NativeValueOracle.Capped.totalize (lt_ (const s 0) count)
  apply Computes.partition s (fun x=>(List.ofFn (f x)).flatten)
    (fun x=>decide (0<n x)) flag left right
  · apply (constant (s∘left) []).computes.congr
    intro p
    have empty_:List.ofFn (f p.val)=[]:=List.length_eq_zero_iff.mp (by rw [List.length_ofFn,p.property])
    change []=(List.ofFn (f p.val)).flatten
    rw [empty_]
    rfl
  · apply positive (fun p:P=>f p.val) (fun p=>p.property) (count.reindex right)
    exact body.reindex (fun z:Σp:P,Fin (n p.val)=>⟨z.1.val,z.2⟩)
  · intro x
    by_cases zero:n x=0
    · exact .inl ⟨⟨x,zero⟩,rfl,by simp [zero]⟩
    · exact .inr ⟨⟨x,Nat.pos_of_ne_zero zero⟩,rfl,by simp [Nat.pos_of_ne_zero zero]⟩

end Paper7.DegreeThreeHamiltonian.FiniteBatch
#print axioms Paper7.DegreeThreeHamiltonian.FiniteBatch.original
