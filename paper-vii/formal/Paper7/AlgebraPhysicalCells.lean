import Paper7.AlgebraCellOwnership

/-! Specialize ordered-cell estimates to literal positions and the
doubled literal subdivision of the fixed permission-cloned formula.
The embeddings are the original positive unit incidences. -/

namespace Paper7.PhysicalCells
open DefinitionalCNF CNFCloning OccurrenceCycle OrdinaryPermissions HCPermissions FixedClause SourceFormula
open HeavyWords CellOwnership CopyCuts NativeNetwork PinOwners
open scoped Classical BigOperators
variable {V:Type} [Fintype V]

theorem positions (F:CNF V):Fintype.card (Position F)=lengthSum F:=(Fintype.card_congr (name F)).trans (copy_count F)

theorem painted_size (F:CNF V) (s:Signs F):lengthSum (graph F s)≤3*lengthSum F:=by
  have e:lengthSum (graph F s)=lengthSum (cloned F):=by
    simp [graph,cloned,sourceAt,OccurrenceCycle.source,lengthSum,List.map_ofFn,Function.comp_def]
  exact e.trans_le (economical_size F)

omit [Fintype V] in
theorem lengths (F:CNF V) (w:ℕ) (width:∀c∈F,c.length≤w):lengthSum F≤w*F.length:=by
  induction F with
  | nil=>simp [lengthSum]
  | cons c F ih=>
    have hc:=width c (List.mem_cons_self ..)
    have hr:=ih (fun _ h=>width _ (List.mem_cons_of_mem _ h))
    change c.length+(F.map List.length).sum≤_
    change (F.map List.length).sum≤_ at hr
    rw [List.length_cons,Nat.mul_add];omega

variable {N K:ℕ} (root:Fin N) (s:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
noncomputable abbrev F := immutable (HCSwitch.loopless N) root s
abbrev M := Fintype.card (CopyCuts.Edge N)
abbrev P := Fintype.card (CopyCuts.Port N K)

theorem edge_dimension: M (N:=N)=N*(N-1):=CopyCuts.edge_card
theorem pin_dimension:P (N:=N) (K:=K)=M (N:=N)*K:=by simp [P,M,Port]

theorem base_cost : lengthSum (HamiltonianPorts.formula (HCSwitch.loopless N) root)≤3000*(N+1)^2*(Nat.clog 2 N+1):=by
  let G:=HCSwitch.loopless N
  have h:=lengths (HamiltonianPorts.formula G root) 3 (HamiltonianPorts.local_arity G root).1
  exact h.trans (by have:= (HamiltonianPorts.formula_size G root).2;nlinarith only [this])

theorem physical_size:lengthSum (F root s)≤3*lengthSum (HamiltonianPorts.formula (HCSwitch.loopless N) root)+9*(M (N:=N)+P (N:=N) (K:=K)):=by
  have h:=painted_size (template (K:=K) (HCSwitch.loopless N) root) (atPos _ s)
  change lengthSum (F root s)≤3*lengthSum (raw (HCSwitch.loopless N) root (fun _=>true) (fun _ _=>true)) at h
  rw [occurrences_raw] at h
  rw [pin_dimension]
  exact h.trans_eq (by dsimp [M];ring)

theorem density (large:6*lengthSum (HamiltonianPorts.formula (HCSwitch.loopless N) root)+18*M (N:=N)≤P (N:=N) (K:=K)):
    2*lengthSum (F root s)≤19*P (N:=N) (K:=K):=by have h:=physical_size root s;omega

theorem eventual (large:2≤N) (copies:180000*(Nat.clog 2 N+1)+18≤K):
    2*lengthSum (F root s)≤19*P (N:=N) (K:=K):=by
  apply density
  rw [pin_dimension,edge_dimension]
  have rel:(N+1)^2≤10*(N*(N-1)):=by
    have e:N-1+1=N:=by omega
    have v:0≤(N-1)*(N-2):=Nat.zero_le _
    have f:N-2+2=N:=by omega
    nlinarith only [large,e,v,f,sq_nonneg (N-2:ℤ)]
  have orig:=base_cost root
  have growth:=Nat.mul_le_mul_right (Nat.clog 2 N+1) rel
  have big:=Nat.mul_le_mul_left (N*(N-1)) copies
  nlinarith only [orig,growth,big]

noncomputable def inPos:CopyCuts.Port N K ↪ Position (F root s):=
  (⟨Sum.inr,Sum.inr_injective⟩:CopyCuts.Port N K ↪ HCPermissions.P (K:=K) (HCSwitch.loopless N)).trans
    (PinOwners.original_pin (HamiltonianPorts.formula _ root) (mark _ root) wanted
      (bits (fun _=>true) (fun _ _=>true)) (atPos _ s))

noncomputable def inWire:CopyCuts.Port N K ↪ Position (F root s)×Bool:=
  (inPos root s).trans ⟨fun p=>(p,true),fun _ _ e=>congrArg Prod.fst e⟩

variable {u:ℕ} {A:Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [Nonempty (Fin K)]

theorem direct_main (cell:Position (F root s)→Word u A×Word u A)
    (printed:∀w z,(Fintype.card A^(u+1))^2*SourceUnions.size cell (w,z)≤2*lengthSum (F root s))
    (dense:2*lengthSum (F root s)≤19*P (N:=N) (K:=K)) (labels:76<3*Fintype.card A) (room:128*Fintype.card A^(u+1)≤N):
    ∃src:WordRestriction.Source N (N/(128*Fintype.card A^(u+1))) K u A,∀p,
      (cell (inPos root s (WordRestriction.pin src p))).1=src.words p.2:=
  CellOwnership.source (inPos root s) cell (fun p=>(cell (inPos root s p)).1) (fun _=>rfl)
    (lengthSum (F root s)) 19 printed dense labels room

theorem appendix_D (cell:(Position (F root s)×Bool)→Word u A×Word u A)
    (printed:∀w z,(Fintype.card A^(u+1))^2*SourceUnions.size cell (w,z)≤2*Fintype.card (Position (F root s)×Bool))
    (dense:2*lengthSum (F root s)≤19*P (N:=N) (K:=K)) (labels:152<3*Fintype.card A) (room:128*Fintype.card A^(u+1)≤N):
    ∃src:WordRestriction.Source N (N/(128*Fintype.card A^(u+1))) K u A,∀p,
      (cell (inWire root s (WordRestriction.pin src p))).1=src.words p.2:=by
  apply CellOwnership.source (inWire root s) cell (fun p=>(cell (inWire root s p)).1) (fun _=>rfl) _ 38 printed _ labels room
  rw [Fintype.card_prod,Fintype.card_bool,positions]
  change 2*(lengthSum (F root s)*2)≤38*P (N:=N) (K:=K)
  omega

#print axioms physical_size
#print axioms density
#print axioms eventual
#print axioms direct_main
#print axioms appendix_D
end Paper7.PhysicalCells
