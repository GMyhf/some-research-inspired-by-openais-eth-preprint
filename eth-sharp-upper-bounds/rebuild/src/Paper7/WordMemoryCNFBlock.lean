import Paper7.WordMemoryCNFAIG

/-! Convert an actual word-circuit Block to width-three signed clauses. Wires
are substituted directly, while every primitive gate has one canonical
witness bit. Circuit composition preserves shared references. -/
namespace Paper7.WordSimulation.GateClauses
open DefinitionalCNF
open Std.Sat (AIG)

def Aux : {I O : Type} → Block I O → Type
  | _,_,.wire _ => Empty
  | _,_,.constant _ | _,_,.binary .. => Unit
  | _,_,.seq a b => Aux a ⊕ Aux b
  | _,_,.fork a b => Aux a ⊕ Aux b
  | _,_,.aig g _ _ => Fin g.decls.size

def gateValues : {I O : Type} → (c : Block I O) → (I → Bool) → Aux c → Bool
  | _,_,.wire _,_ => Empty.elim
  | _,_,.constant b,_ => fun _ => b
  | _,_,.binary op i j,x => fun _ => op (x i) (x j)
  | _,_,.seq a b,x => Sum.elim (gateValues a x) (gateValues b (a.run x))
  | _,_,.fork a b,x => Sum.elim (gateValues a x) (gateValues b x)
  | _,_,.aig g ins _,x => aigValue g (x ∘ ins)

structure Formula (X O : Type) where
  clauses : CNF X
  out : O → Ref X

def encode {X : Type} : {I O : Type} → (c : Block I O) → (I → Ref X) → (Aux c → X) → Formula X O
  | _,_,.wire f,p,_ => ⟨[],p ∘ f⟩
  | _,_,.constant b,_,f => ⟨constant (f ()) b,fun _ => pos (f ())⟩
  | _,_,.binary op i j,p,f => ⟨binary (f ()) op (p i) (p j),fun _ => pos (f ())⟩
  | _,_,.seq a b,p,f =>
    let l := encode a p (f ∘ Sum.inl)
    let r := encode b l.out (f ∘ Sum.inr)
    ⟨l.clauses++r.clauses,r.out⟩
  | _,_,.fork a b,p,f =>
    let l := encode a p (f ∘ Sum.inl)
    let r := encode b p (f ∘ Sum.inr)
    ⟨l.clauses++r.clauses,Sum.elim l.out r.out⟩
  | _,_,.aig g ins out,p,f =>
    ⟨aigCNF g (p ∘ ins) f,fun o => signed (f ⟨(out o).gate,(out o).hgate⟩) (out o).invert⟩

theorem encode_small {I O X : Type} (c : Block I O) (p : I → Ref X) (f : Aux c → X) :
    Small (encode c p f).clauses c.gates := by
  induction c generalizing X with
  | wire => exact empty_small
  | constant => exact constant_small _ _
  | binary => exact binary_small .. 
  | seq a b ha hb => exact append_small (ha p _) (hb _ _)
  | fork a b ha hb => exact append_small (ha p _) (hb p _)
  | aig => exact aig_small .. 

def reads (v : X → Bool) (p : I → Ref X) (i : I) := literalValue v (p i)

theorem encode_spec {I O X : Type} (c : Block I O) (p : I → Ref X) (f : Aux c → X) (v : X → Bool) :
    (Holds (encode c p f).clauses v ↔ ∀ i, v (f i) = gateValues c (reads v p) i) ∧
      (Holds (encode c p f).clauses v → reads v (encode c p f).out = c.run (reads v p)) := by
  induction c generalizing X with
  | wire g => exact ⟨⟨fun _ i => i.elim,fun _ _ h => by cases h⟩,fun _ => rfl⟩
  | constant b =>
    refine ⟨(constant_spec v _ b).trans ⟨fun h i => by cases i; exact h,fun h => h ()⟩,?_⟩
    intro sat
    funext i
    exact (constant_spec v _ b).mp sat
  | binary op i j =>
    refine ⟨(binary_spec v _ op (p i) (p j)).trans ⟨fun h u => by cases u; exact h,fun h => h ()⟩,?_⟩
    intro sat
    funext u
    exact (binary_spec ..).mp sat
  | @aig I O n g ins out =>
    refine ⟨aig_unique g (p ∘ ins) f v,?_⟩
    intro sat
    funext o
    change literalValue v (signed _ _) = _
    rw [signed_value,(aig_unique g (p ∘ ins) f v).mp sat]
    rfl
  | seq a b ha hb =>
    let l := encode a p (f ∘ Sum.inl)
    let r := encode b l.out (f ∘ Sum.inr)
    have L := ha p (f ∘ Sum.inl) v
    have R := hb l.out (f ∘ Sum.inr) v
    change (Holds (l.clauses++r.clauses) v ↔ _) ∧ (Holds (l.clauses++r.clauses) v → _)
    rw [holds_append]
    constructor
    · constructor
      · rintro ⟨hl,hr⟩ i
        change Aux a ⊕ Aux b at i
        cases i with
        | inl u => exact L.1.mp hl u
        | inr u =>
          have eq := R.1.mp hr u
          change v (f (.inr u)) = gateValues b (reads v l.out) u at eq
          rw [L.2 hl] at eq
          exact eq
      · intro vals
        have hl := L.1.mpr (fun i => vals (.inl i))
        refine ⟨hl,R.1.mpr (fun i => ?_)⟩
        change v (f (.inr i)) = gateValues b (reads v l.out) i
        rw [L.2 hl]
        exact vals (.inr i)
    · rintro ⟨hl,hr⟩
      change reads v r.out = b.run (a.run (reads v p))
      rw [←L.2 hl]
      exact R.2 hr
  | fork a b ha hb =>
    let l := encode a p (f ∘ Sum.inl)
    let r := encode b p (f ∘ Sum.inr)
    have L := ha p (f ∘ Sum.inl) v
    have R := hb p (f ∘ Sum.inr) v
    change (Holds (l.clauses++r.clauses) v ↔ _) ∧ (Holds (l.clauses++r.clauses) v → _)
    rw [holds_append]
    constructor
    · constructor
      · rintro ⟨hl,hr⟩ i
        change Aux a ⊕ Aux b at i
        cases i with
        | inl u => exact L.1.mp hl u
        | inr u => exact R.1.mp hr u
      · intro vals
        exact ⟨L.1.mpr (fun i => vals (.inl i)),R.1.mpr (fun i => vals (.inr i))⟩
    · rintro ⟨hl,hr⟩
      funext o
      cases o with
      | inl i => exact congrFun (L.2 hl) i
      | inr i => exact congrFun (R.2 hr) i

def diagram {I O : Type} (c : Block I O) : Formula (I ⊕ Aux c) O :=
  encode c (fun i => pos (.inl i)) Sum.inr

theorem exact_trace {I O : Type} (c : Block I O) (x : I → Bool) (w : Aux c → Bool) :
    Holds (diagram c).clauses (Sum.elim x w) ↔ w = gateValues c x := by
  exact (encode_spec c _ _ (Sum.elim x w)).1.trans funext_iff.symm

theorem output_value {I O : Type} (c : Block I O) (x : I → Bool) :
    reads (Sum.elim x (gateValues c x)) (diagram c).out = c.run x :=
  (encode_spec c _ _ _).2 ((exact_trace c _ _).mpr rfl)

def accepted {I O : Type} (c : Block I O) (o : O) : CNF (I ⊕ Aux c) :=
  (diagram c).clauses ++ [[(diagram c).out o]]

theorem accepted_iff {I O : Type} (c : Block I O) (o : O) (x : I → Bool) (w : Aux c → Bool) :
    Holds (accepted c o) (Sum.elim x w) ↔ w = gateValues c x ∧ c.run x o = true := by
  rw [accepted,holds_append,exact_trace]
  apply and_congr_right
  rintro rfl
  have val := congrFun (output_value c x) o
  simp only [Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,List.any_nil,Bool.or_false]
  exact val ▸ Iff.rfl

theorem accepted_size {I O : Type} (c : Block I O) (o : O) :
    (accepted c o).length ≤ 4*c.gates+1 ∧ ∀ clause ∈ accepted c o,clause.length≤3 := by
  obtain ⟨size,width⟩ := encode_small c (fun i => pos (Sum.inl i : I ⊕ Aux c)) Sum.inr
  refine ⟨by simpa [accepted,diagram] using Nat.add_le_add_right size 1,?_⟩
  intro clause member
  rcases List.mem_append.mp member with h | h
  · exact width clause h
  · obtain rfl := List.mem_singleton.mp h
    exact (by decide : 1≤3)

end Paper7.WordSimulation.GateClauses
#print axioms Paper7.WordSimulation.GateClauses.exact_trace
#print axioms Paper7.WordSimulation.GateClauses.accepted_size
