import Paper7.OrdinaryMenuCoreMass
import Paper7.AlgebraTwoPrinted
import Paper7.AlgebraCoordinateMass

/-! The variable positive signs occupy their actual old clause endpoints.
Project the original pre-filler ordered-cell table first to its retained
row word and then to a single symbol. The numerical error can be made
arbitrarily small before fixing either of the padding layouts. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open SourceUnions HeavyWords TwoPrinted DefinitionalCNF PhysicalCells
open scoped Classical BigOperators
variable {N u v:ℕ} {A:Type} {root:Fin N} {seed:Pins N→Bool} (g:Layouts u v A root seed)
def ownerProjection {v:ℕ} (o:DOrder v):DWord v×DWord v≃Word v (Fin 64)×(Word v (Fin 64)×DWord v):=
  (((ActiveCells.coordinates (A:=Fin 64) o).prodCongr (Equiv.refl (DWord v))).trans (Equiv.prodAssoc ..))
theorem d_full (t:ℕ) (ht:0<t) (large:2≤N) (copies:1000000*(t+1)≤Nat.clog 2 N) (Δ:ℕ)
    (ample:2*t^2*(cellCount v)^2*Δ≤wires root seed) (coll:Collision g Δ) (w:Word v (Fin 64)):
    t^2*(64^(v+1)*size (appendixOwner g) w)≤(t+1)*(18*t+1)*P (N:=N) (K:=printedK N):=by
  let M:=wires root seed
  let D:=cellCount v
  have cells(z:DWord v×DWord v):t*(D*size (fullCell g) z)≤(t+1)*M:=
    cell_eps (d:=Fintype.card_pos) ht ample (coll z)
  have one:=projection (inWire root seed) (fullCell g) (ownerProjection g.activeOrder) t ht _ cells w
  change t*(Fintype.card (Word v (Fin 64))*size (appendixOwner g) w)≤(t+1)*M at one
  have size_:Fintype.card (Word v (Fin 64))=64^(v+1):=by simp only [Word,Fintype.card_fun,Fintype.card_fin]
  rw [size_] at one
  have raw:t*M≤(18*t+1)*P (N:=N) (K:=printedK N):=by
    rw [show M=2*OrdinaryPermissions.lengthSum (F root seed) from by change Fintype.card (_×Bool)=_;rw [Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm]]
    exact leading t large copies root seed
  calc _=t*(t*(64^(v+1)*size (appendixOwner g) w)):=by ring
       _≤t*((t+1)*M):=Nat.mul_le_mul_left t one
       _=(t+1)*(t*M):=by ring
       _≤(t+1)*((18*t+1)*P):=Nat.mul_le_mul_left _ raw
       _=_:=by ring
theorem d_nineteen (large:2≤N) (copies:101000000≤Nat.clog 2 N) (Δ:ℕ)
    (ample:20000*(cellCount v)^2*Δ≤wires root seed) (coll:Collision g Δ) (w:Word v (Fin 64)):
    64^(v+1)*size (appendixOwner g) w≤19*P (N:=N) (K:=printedK N):=by
  have one:=d_full g 100 (by decide) large copies Δ ample coll w
  omega
theorem d_symbol (large:2≤N) (copies:101000000≤Nat.clog 2 N) (Δ:ℕ)
    (ample:20000*(cellCount v)^2*Δ≤wires root seed) (coll:Collision g Δ) (i:Fin (v+1)) (b:Fin 64):
    10*size (fun e=>appendixOwner g e i) b<3*P (N:=N) (K:=printedK N):=by
  have cap(w:Word v (Fin 64)):Fintype.card (Fin 64)^(v+1)*size (appendixOwner g) w≤19*P (N:=N) (K:=printedK N):=by
    rw [Fintype.card_fin];exact d_nineteen g large copies Δ ample coll w
  have single:=CoordinateMass.coordinate (appendixOwner g) _ cap i b
  rw [Fintype.card_fin] at single
  have Ppos:0<P (N:=N) (K:=printedK N):=by rw [pin_dimension,edge_dimension];exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (PrintedWidths.positive_copies N)
  omega
end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.d_full
#print axioms Paper7.OrdinaryMenuCore.d_symbol
