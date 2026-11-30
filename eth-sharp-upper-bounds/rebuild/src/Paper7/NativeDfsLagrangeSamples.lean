import Paper7.NativeDfsLagrangeRingFile
import Paper7.AlgebraPermissionJetInverseSource

/-! Ordinate vectors are concatenated complete physical coordinates,
followed by the lower coefficients of the original monic polynomial.
The companion table can be generated in place after the final ordinate. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeBinary FinitePrecision NativeDfsRing WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open scoped Polynomial

def vectors (w ell e N:ℕ) (blocks:ℕ→ℕ→ℕ→Word w):List Bool:=
  (List.range N).flatMap (fun i=>xBlock w ell e (blocks i))
theorem vector_length (w ell e N:ℕ) (blocks:ℕ→ℕ→ℕ→Word w):
    (vectors w ell e N blocks).length=NativeJetStore.size w ell e*N:=by
  rw [vectors,PermissionCoordinateBlocks.blocks_length (fun i=>xBlock w ell e (blocks i)) N (ell*e*w) (fun _=>bytes ..)];unfold NativeJetStore.size;ring
theorem block_view (w ell e N a:ℕ) (blocks:ℕ→ℕ→ℕ→Word w) (m:ℤ→Bool)
    (raw:view m a (vectors w ell e N blocks).length=vectors w ell e N blocks):
    ∀i<N,let S:=NativeJetStore.size w ell e;view m (a+S*i) S=xBlock w ell e (blocks i):=by
  let S:=NativeJetStore.size w ell e
  have bytes_ (j:ℕ):(xBlock w ell e (blocks j)).length=S:=(bytes ..).trans (Nat.mul_comm ..)
  induction N with
  | zero=>intro i hi;omega
  | succ k ih=>
    have cut:vectors w ell e (k+1) blocks=vectors w ell e k blocks++xBlock w ell e (blocks k):=by
      simp only [vectors,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [cut] at raw
    obtain ⟨first,last⟩:=view_split m a _ _ raw
    intro i hi;rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih first i lt
    · simpa only [vector_length,bytes_] using last

theorem block_input {w ell n:ℕ} (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (deg:f.natDegree=n+1)
    (m:ℤ→Bool) (a:ℕ) (x:AlgebraWord f w ell)
    (raw:view m a (NativeJetStore.size w ell (n+1))=xBlock w ell (n+1) (array f hm deg x)):rep f hm deg m a x:=by
  let e:=n+1;let data:=array f hm deg x
  have len:(xBlock w ell e data).length=NativeJetStore.size w ell e:=(bytes ..).trans (Nat.mul_comm ..)
  intro r k hr hk
  have one:=field w (ell*e) a (r*e+k) (fun q=>data (q/e) (q%e)) m (PermissionCoordinateGrid.address_lt _ _ _ _ hr hk) (len ▸ raw)
  dsimp only at one;rw [(digits r k e hk).1,(digits r k e hk).2] at one;exact one

def source {n w ell:ℕ} (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (deg:f.natDegree=n+1) (N:ℕ) (y:ℕ→AlgebraWord f w ell):List Bool:=
  vectors w ell (n+1) N (fun i=>array f hm deg (y i))++words w (n+1) (fun i=>if h:i<n+1 then TruncatedProbeMenu.reduce w (coeffs f ⟨i,h⟩) else 0)

theorem source_fields {w ell n:ℕ} (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (deg:f.natDegree=n+1) (N:ℕ) (y:ℕ→AlgebraWord f w ell):
    let e:=n+1;let S:=NativeJetStore.size w ell e;let input:=source f hm deg N y;let m:=memory input
    input.length=S*N+w*e ∧ (∀i<N,rep f hm deg m (S*i) (y i)) ∧
      ∀i:Fin e,view m (S*N+w*i.val) w=encode w (TruncatedProbeMenu.reduce w (coeffs f i)):=by
  let e:=n+1;let S:=NativeJetStore.size w ell e
  let X:=fun i=>array f hm deg (y i);let before_:=vectors w ell e N X
  let c:=fun i=>if h:i<e then TruncatedProbeMenu.reduce w (coeffs f ⟨i,h⟩) else 0
  let after_:=words w e c;let m:=memory (before_++after_)
  have len:before_.length=S*N:=vector_length ..
  obtain ⟨xs,cs⟩:=view_split m 0 before_ after_ (memory_view _)
  refine ⟨?_,?_,?_⟩
  · change (before_++after_).length=S*N+w*e;rw [List.length_append,len,show after_.length=e*w from bytes ..,Nat.mul_comm e w]
  · intro i hi;apply block_input f hm deg
    simpa only [Nat.zero_add] using block_view w ell e N 0 X m xs i hi
  · intro i;have word_:=field w e (0+before_.length) i c m i.isLt cs
    simpa only [len,Nat.zero_add,c,dif_pos (show i.val<e from i.isLt)] using word_

def companion (w n t b:Term k):Family k:=
  let e:=offset n 1
  .seq (PermissionCompanionPrint.tableT w n t b ((Term.constant 2).times e)) (PermissionCompanionCombined.scatterT w e t b)
theorem companion_rows (w n t b:Term k) (v:Fin k→ℕ):
    (companion w n t b).rows v=PermissionCompanionTable.tableRows (w.eval v) (n.eval v) (t.eval v) (b.eval v):=by
  dsimp only [companion,Family.rows,offset]
  rw [PermissionCompanionPrint.printed_table,PermissionCompanionCombined.scatter]
  simp only [PermissionCompanionTable.tableRows,Term.times_value,Term.plus,Term.eval,Bin.eval,PermissionCompanionCombined.scatterCode]

theorem made_table {w n:ℕ} (f:TruncatedProbeMenu.Base[X]) (t:ℕ) (m:ℤ→Bool)
    (raw:∀i:Fin (n+1),view m (t+w*i.val) w=encode w (TruncatedProbeMenu.reduce w (coeffs f i))):
    let e:=n+1;let b:=t+w*(e*e*e);let out:=rows 0 m (PermissionCompanionTable.tableRows w n t b)
    (∀j:ℕ,j<t → out j=m j) ∧ tableHolds out e t (table (n:=n) f w):=by
  let e:=n+1;let b:=t+w*(e*e*e)
  have order:e≤e*e*e:=by have a:e≤e*e:=Nat.le_mul_of_pos_right _ (by omega);exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨keep,got⟩:=PermissionCompanionTable.produced t b (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) m
    (Nat.add_le_add_left (Nat.mul_le_mul_left w order) t) le_rfl raw
  refine ⟨keep,?_⟩;intro i j k hi hj hk;change k<n+1 at hk
  simpa only [PermissionJetRingRegisters.table,PermissionCompanionSource.matrix,dif_pos hk,coeffAt] using got ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.source_fields
#print axioms Paper7.NativeDfsLagrange.made_table
