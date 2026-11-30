import Paper7.CircuitBlocksRaceSize

/-! Two canonical real partitions: one block enumerates the original
input cube; one owner for each input and gate yields degree at most three.
Both preserve the original program and original output pointer. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open SharedCircuit TruthCNF BlockEntry Source Placed
open scoped BigOperators

def whole (c:Core):Plan c where
  blocks:=1
  owners:=⟨fun _=>0,fun _=>0⟩
  labels:=by have:=c.output.isLt;omega

def atomic (c:Core):Plan c where
  blocks:=c.w+c.g
  owners:=⟨Fin.castAdd c.g,Fin.natAdd c.w⟩
  labels:=le_rfl

theorem whole_export (c:Core) (s:Signal c.w c.g):exported (whole c).owners c.program s=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨b,hit⟩:=(exports ..).mp yes
  exact ((consuming ..).mp hit).1 (by change (_:Fin 1)=_;exact Subsingleton.elim _ _)

theorem whole_empty (c:Core):IsEmpty (placement (whole c).owners c.program).Port:=by
  refine ⟨?_⟩;intro q
  cases q with
  | inl i=>
    have h:=i.property
    change exported (whole c).owners c.program (.inl i.val)=true at h
    rw [whole_export] at h;cases h
  | inr j=>
    have h:=j.property
    change exported (whole c).owners c.program (.inr j.val)=true at h
    rw [whole_export] at h;cases h

theorem whole_interfaces (c:Core):(whole c).partition.I=0:=by
  letI:=whole_empty c
  change ∑q:(placement (whole c).owners c.program).Port,(roster (whole c).owners c.program q).length=0
  exact Finset.sum_eq_zero (fun q _=>isEmptyElim q)

theorem whole_edges (c:Core):(whole c).partition.M=0:=by
  have bound:=(graph_degrees (whole c).partition).1
  rw [whole_interfaces] at bound;omega

theorem whole_private (c:Core) (j:Fin 1):hidden (whole c).owners c.program j=c.w:=by
  let eq:(placement (whole c).owners c.program).Priv j≃Fin c.w:={
    toFun:=Subtype.val
    invFun:=fun i=>⟨i,whole_export c (.inl i),by change (0:Fin 1)=j;exact Subsingleton.elim _ _⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  rw [←(dimensions (whole c).owners c.program j).2]
  exact (Fintype.card_congr eq).trans (Fintype.card_fin _)

theorem whole_height (c:Core):(whole c).partition.height=c.w:=by
  apply le_antisymm
  · apply Finset.sup_le;intro j _;exact (whole_private c j).le
  · have h:=Finset.le_sup (f:=hidden (whole c).owners c.program) (Finset.mem_univ (0:Fin 1))
    rw [whole_private] at h;exact h

theorem atomic_owner (c:Core) (s:Signal c.w c.g):producer (atomic c).owners s=signalOrder s:=by
  cases s <;>rfl

def operands (a:Gate (Fin w) g):Finset (Signal w g):=match a with
  | .constant _=>∅
  | .input i=>{.inl i}
  | .binary _ u v=>{.inr u,.inr v}

theorem operands_size (a:Gate (Fin w) g):(operands a).card≤2:=by
  cases a with
  | constant _=>simp [operands]
  | input _=>simp [operands]
  | binary op u v=>exact (Finset.card_insert_le ..).trans (by simp)

theorem read_operand (a:Gate (Fin w) g) (s:Signal w g) (yes:reads a s=true):s∈operands a:=by
  cases a <;>cases s <;>simp_all [reads,operands]
  exact yes.imp Eq.symm Eq.symm

def near (c:Core) (b:Fin (c.w+c.g)):Finset (Signal c.w c.g):=
  insert (signalOrder.symm b) (match signalOrder.symm b with
    | .inl _=>∅
    | .inr j=>operands (record c.program j))

theorem near_size (c:Core) (b:Fin (c.w+c.g)):(near c b).card≤3:=by
  apply (Finset.card_insert_le ..).trans
  cases h:signalOrder.symm b with
  | inl _=>simp
  | inr j=>
    change (operands (record c.program j)).card+1≤3
    have:=operands_size (record c.program j);omega

theorem touched_near (c:Core) (b:Fin (c.w+c.g)) (q:(placement (atomic c).owners c.program).Port)
    (hit:(placement (atomic c).owners c.program).Touches c.program b q):
    signal (atomic c).owners c.program q∈near c b:=by
  have actual:attached (atomic c).owners c.program q b=true:=(touches ..).mpr hit
  rw [attached,Bool.or_eq_true,decide_eq_true_eq] at actual
  rcases actual with own|call
  · rw [atomic_owner] at own
    have eq:signal (atomic c).owners c.program q=signalOrder.symm b:=
      signalOrder.injective (own.trans (signalOrder.apply_symm_apply b).symm)
    rw [eq];exact Finset.mem_insert_self ..
  · obtain ⟨_,j,owner,reads_⟩:=(consuming ..).mp call
    have eq:signalOrder.symm b=Sum.inr j:=by
      apply signalOrder.injective
      rw [signalOrder.apply_symm_apply]
      exact owner.symm
    apply Finset.mem_insert_of_mem
    rw [eq]
    exact read_operand _ _ reads_

theorem atomic_incidence (c:Core) (b:Fin (c.w+c.g)):
    Fintype.card ((chain (atomic c).owners c.program).incidence b)≤3:=by
  let embed:(chain (atomic c).owners c.program).incidence b→↥(near c b):=fun q=>
    let p:=incident (atomic c).owners c.program b q
    ⟨signal (atomic c).owners c.program p.val,touched_near c b p.val p.property⟩
  have inj:Function.Injective embed:=by
    intro a z same
    apply (incident (atomic c).owners c.program b).injective
    apply Subtype.ext
    exact signal_inj _ _ (congrArg Subtype.val same)
  exact (Fintype.card_le_of_injective embed inj).trans ((Fintype.card_coe _).le.trans (near_size c b))

theorem atomic_degree (c:Core):Monomial.SourceGraph.degree (atomic c).partition.data≤3:=by
  have max_:maxPorts (atomic c).owners c.program≤3:=Finset.sup_le (fun b _=>atomic_incidence c b)
  exact (graph_degrees (atomic c).partition).2.trans (max_le max_ le_rfl)

theorem atomic_interfaces (c:Core):(atomic c).partition.I≤3*(c.w+c.g):=by
  classical
  let O:=(atomic c).owners
  change interfaces O c.program≤3*(c.w+c.g)
  rw [←actual_pins O c.program]
  have fibers:Fintype.card (chain O c.program).Pin=
      ∑b:Fin (c.w+c.g),Fintype.card ((chain O c.program).incidence b):=by
    change Fintype.card (chain O c.program).Pin=
      ∑b:Fin (c.w+c.g),Fintype.card {q:(chain O c.program).Pin//(chain O c.program).block q=b}
    simp_rw [Fintype.card_subtype]
    exact Finset.card_eq_sum_card_fiberwise (f:=(chain O c.program).block)
      (s:=Finset.univ) (t:=Finset.univ) (by intro q _;exact Finset.mem_univ _)
  rw [fibers]
  calc (∑b:Fin (c.w+c.g),Fintype.card ((chain O c.program).incidence b))
      ≤∑_:Fin (c.w+c.g),3:=Finset.sum_le_sum (fun b _=>atomic_incidence c b)
       _=3*(c.w+c.g):=by simp [Nat.mul_comm]

theorem atomic_hidden (c:Core) (b:Fin (c.w+c.g)):hidden (atomic c).owners c.program b≤1:=by
  let P:=(placement (atomic c).owners c.program).Priv b
  have inj:Function.Injective (fun _:P=>(0:Fin 1)):=by
    intro a z _
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun i:Fin (c.w+c.g)=>i.val) (a.property.2.trans z.property.2.symm)
  have card:=Fintype.card_le_of_injective (fun _:P=>(0:Fin 1)) inj
  rw [Fintype.card_fin] at card
  rw [←(dimensions (atomic c).owners c.program b).2]
  exact card

theorem atomic_height (c:Core):(atomic c).partition.height≤1:=
  Finset.sup_le (fun b _=>atomic_hidden c b)

theorem atomic_edges (c:Core):(atomic c).partition.M≤12*(c.w+c.g):=
  (graph_degrees (atomic c).partition).1.trans (by
    have h:=Nat.mul_le_mul_left 4 (atomic_interfaces c)
    simpa only [←Nat.mul_assoc] using h)

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.whole_height
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.atomic_degree
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.atomic_height
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.atomic_edges
