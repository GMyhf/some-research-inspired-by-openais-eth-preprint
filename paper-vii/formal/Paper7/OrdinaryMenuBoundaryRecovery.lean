import Paper7.OrdinaryMenuBoundaryNamedRoot
import Paper7.OrdinaryMenuHighRecovery

/-! High-only recovery on the positive boundary packing before its
port-preserving transport to ordinal literal names. All assignment
weights are one, including the two choices at each unused variable. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Recovery
open SourceSeats SourceFormula DefinitionalCNF OrdinaryPermissions CNFCloning OrdinaryMenuCore.Padded
open NativeNetwork NativePackets NativeMesh NativeShadow NativeOrder TruncatedProbeMenu GlobalLayout.Relation
open scoped Classical Polynomial BigOperators
attribute [local irreducible] NamedD.oldLabel NamedD.subdivisionLabel Boundary.placement
variable {X R B:Type} [Fintype X] [DecidableEq X] [CommRing R] [CommRing B] (s:Scheduled.Source X)

abbrev tables:=physicalTable s.F (fun _ _=>(1:R))

def frozen (T:OrdinaryMenu.Tensors (sideOwner s.F) R)
    (nodes:Points s.dim_ s.depth_→Fin (NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)→B)
    (sep:∀t,NativeProbes.Separated (nodes t)):Frozen B (s.network T):=
  SourceSeats.root (s.network T) (s.numbering T) (s.rowWord T) (s.colWord T) (s.labels T)
    s.active s.clock_room.1 s.clock_room.2.1 s.clock_room.2.2 nodes sep

theorem mass:NativePackets.wires s.sourcePackets=SourceSchedule.physical s.level_:=s.packed_mass

theorem original_count:contraction (s.network (tables (R:=R) s))=(Fintype.card {x:X→Bool//Holds s.F x}:R):=by
  have h:=SourceFormula.padded_formula s.F (fun _ _=>(1:R)) s.rows s.cols (SourceSeats.height s.dim_ s.copies_)
  simpa only [Finset.prod_const_one,Finset.sum_const,Finset.card_univ,nsmul_one] using h

variable {f:Polynomial Base} (hf:f.Monic) (hd:0<f.natDegree) {ell:ℕ}
  (nodes:Points s.dim_ s.depth_→Fin (NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)→Coeff f ell)
  (sep:∀t,NativeProbes.Separated (nodes t))
local notation "R₀" => Coeff f ell
local notation "T₀" => tables (R:=R₀) s
local notation "H₀" => frozen s T₀ nodes sep
local notation "cut₀" => SourceSchedule.physical s.level_/(4*2^s.dim_)
local notation "ord₀" => numericOrder hf hd ell
local notation "bas₀" => twoBasis hf hd ell

theorem width (p:ℕ) (t:(H₀).Point):cut₀≤(H₀).index p t+1:=by
  have h:8*NativePackets.wires s.sourcePackets<(H₀).index p t+1:=(H₀).declared_width p t
  rw [s.packed_mass] at h
  have l:=Nat.div_le_self (SourceSchedule.physical s.level_) (4*2^s.dim_)
  omega

theorem word (p:ℕ) (t:(H₀).Point) (j:(H₀).Probe):
    (2:NativeWords.Word R₀ ((H₀).index p t+1))^cut₀∣ProbeAccess.word ord₀ H₀ p t j:=by
  rw [Schedule.full_power s.F s.D s.big]
  exact chart_word (s.network T₀) (s.numbering T₀) (s.rowWord T₀) (s.colWord T₀) (s.labels T₀) (s.positive T₀)
    ((ord₀).coeff.comp (ord₀).base) ((H₀).index p t) t (t.property.2.trans_le s.clock_room.2.1) ((ord₀).coeff (nodes t j))

theorem count (he:0<ell):countAnswer hf hd (OrdinaryMenuHigh.filled hf hd H₀ cut₀
    (ProbeAccess.asked bas₀ ord₀ H₀ (Fintype.card X) cut₀))=Fintype.card {x:X→Bool//Holds s.F x}:=by
  refine OrdinaryMenuHigh.reconstructed_at hf hd H₀ he _ _ (original_count s) ?_ ?_ ?_
  · have bound:=Fintype.card_subtype_le (fun x:X→Bool=>Holds s.F x)
    rw [Fintype.card_fun,Fintype.card_bool] at bound
    exact bound.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_succ_self _))
  · exact width s nodes sep _
  · exact word s hf hd nodes sep _

theorem question_count (p U:ℕ) (cap:∀t:(H₀).Point,(H₀).index p t+1≤U):
    Fintype.card (ProbeAccess.Address (I:=Fin f.natDegree×Fin ell) H₀ p cut₀)≤
      (2*2^s.dim_)*(SourceSchedule.physical s.level_*(2^(s.dim_+1)-1)+1)*(f.natDegree*ell)*U:=by
  have queries:=ProbeAccess.query_count (I:=Fin f.natDegree×Fin ell) H₀ p cut₀ U cap
  change _≤2^(s.dim_+1)*(NativePackets.wires s.sourcePackets*(2^(s.dim_+1)-1)+1)*Fintype.card (Fin f.natDegree×Fin ell)*U at queries
  simpa only [s.packed_mass,Fintype.card_prod,Fintype.card_fin,pow_succ' 2 s.dim_] using queries
end Paper7.OrdinaryMenuPublic.Boundary.Recovery
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Recovery.original_count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Recovery.word
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Recovery.count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Recovery.question_count
