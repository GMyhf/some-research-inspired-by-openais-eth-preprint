import Paper7.GlobalLayoutReadout
import Paper7.FinitePrecisionMenuRecovery
import Paper7.AlgebraSourceCNFGraph

/-! The high-only query list is indexed before any returns. Fill every omitted
low position with zero at the actual tapered width, then use the original
Lagrange and Hermite rows and the two constant power-basis coordinates. -/
noncomputable section
namespace Paper7.OrdinaryMenuHigh
open NativeNetwork NativePackets NativeShadow NativeMesh NativeBudget NativeOrder ProbeBits
open GlobalLayout.Relation TruncatedProbeMenu SourceFormula DefinitionalCNF
open scoped Classical Polynomial BigOperators
variable {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) {ell p:ℕ}
local notation "A" => Coeff f ell
local notation "D" => numericOrder hf hd ell
local notation "bs" => twoBasis hf hd ell
variable {N:Net (Coeff f ell)} (G:Frozen (Coeff f ell) N)
def filled (cut:ℕ) (answers:ProbeAccess.Answers (I:=Fin f.natDegree×Fin ell) G p cut):Reply A N p:=
  ⟨G,fun t j=>NativeWords.reduce A _ (ProbeAccess.assembleWord bs (G.index p t+1) cut (answers t j))⟩
theorem width (t:G.Point):wires G.F.P/16≤G.index p t+1:=by
  have m:=Nat.div_le_self (wires G.F.P) 16
  have q:wires G.F.P≤8*wires G.F.P*(G.a+1):=by nlinarith only [Nat.zero_le (wires G.F.P*G.a)]
  unfold Frozen.index extra;omega
theorem reconstructed_at (he:0<ell) (cut n:ℕ) (origin:contraction N=(n:A)) (keep:n<2^(p+1))
    (fit:∀t:G.Point,cut≤G.index p t+1)
    (zero:∀t j,(2:NativeWords.Word A (G.index p t+1))^cut∣ProbeAccess.word D G p t j):
    countAnswer hf hd (filled hf hd G cut (ProbeAccess.asked bs D G p cut))=n:=by
  apply exact_count hf hd he _ _ n origin keep
  intro t j;exact ProbeAccess.assembled bs _ cut _ (fit t) (zero t j)
theorem reconstructed (he:0<ell) (n:ℕ) (origin:contraction N=(n:A)) (keep:n<2^(p+1))
    (zero:∀t j,(2:NativeWords.Word A (G.index p t+1))^(wires G.F.P/16)∣ProbeAccess.word D G p t j):
    countAnswer hf hd (filled hf hd G _ (ProbeAccess.asked bs D G p (wires G.F.P/16)))=n:=by
  apply exact_count hf hd he _ _ n origin keep
  intro t j;exact ProbeAccess.assembled bs (G.index p t+1) (wires G.F.P/16) (ProbeAccess.word D G p t j) (width G t) (zero t j)

variable {a h u:ℕ} {V:Type} [Fintype V] (F:CNF V)
  (l:Nodes F→SourceSeats.Word a 64) (c:CNFCloning.Position F→SourceSeats.Word a 64)
local notation "own" => sideOwner F
local notation "T" => physicalTable F (fun _ _=>(1:A))
variable (ha:0<a) (fit:∀i j,SourceFilling.adjust (SourceHost.oldLoad (sideOwner F) l c i j)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
  (hu:0<u) (ua:u≤a) (enough:u≤wires (SourceSeats.full a (SourceSeats.pages a 64 (2*OrdinaryMenu.baselineQuarter a h))))
  (z:Points a u→Fin (wires (SourceSeats.full a (SourceSeats.pages a 64 (2*OrdinaryMenu.baselineQuarter a h)))*(2^(a+1)-1)+1)→Coeff f ell)
  (sep:∀t,NativeProbes.Separated (z t))
local notation "root" => StrongMenu.root (a:=a) (h:=h) (u:=u) own l c T ha fit hu ua enough z sep

theorem clauses (he:0<ell) (retain:Fintype.card {x:V→Bool//Holds F x}<2^(p+1)):
    countAnswer hf hd (filled hf hd root _ (ProbeAccess.asked bs D root p (wires (root).F.P/16)))=
      Fintype.card {x:V→Bool//Holds F x}:=by
  have origin : contraction (OrdinaryMenu.graph (h:=h) own l c T) = (Fintype.card {x:V→Bool//Holds F x}:A) := by
    rw [OrdinaryMenu.original_count,SourceHost.subdivision,SourceFormula.tensor_value,CNFPortNetwork.models_sum];simp
  exact reconstructed hf hd root he _ origin retain (StrongMenu.probe_power own l c T ha fit hu ua enough z sep D p)

theorem query_count (U:ℕ) (cap:∀t:(root).Point,(root).index p t+1≤U):
    Fintype.card (ProbeAccess.Address (I:=Fin f.natDegree×Fin ell) root p (wires (root).F.P/16))≤
      (2*2^a)*(wires (root).F.P*(2^(a+1)-1)+1)*(f.natDegree*ell)*U:=by
  have sched:=ProbeAccess.query_count (I:=Fin f.natDegree×Fin ell) root p (wires (root).F.P/16) U cap
  have arity : (root).a=a:=rfl
  simpa only [arity,Fintype.card_prod,Fintype.card_fin,pow_succ' 2 a] using sched
end Paper7.OrdinaryMenuHigh
#print axioms Paper7.OrdinaryMenuHigh.clauses
#print axioms Paper7.OrdinaryMenuHigh.query_count
