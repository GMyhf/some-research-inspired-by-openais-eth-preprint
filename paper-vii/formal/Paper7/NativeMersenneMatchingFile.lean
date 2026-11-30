import Paper7.NativeMersenneBareSource
import Paper7.NativeGraphOriginalSize
import Paper7.AlgebraPermissionExposedPairFilter

/-! Original one-port matching records contain both actual vertex
pointers and both pinned spins. Their standard source carries just M
and the initial precision, and one fixed transducer returns all bits
of the sum proved for this particular matching family and chart. -/
noncomputable section
namespace Paper7.NativeMersenne.Scale
open NativePhysicalSlots ModeLabels SelectedRows NativeBinary WordSimulation.MultiTape
  CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Polynomial BigOperators
attribute [local instance] tableType

def edgeLoc (s:ℕ):Fin (edges s)≃Fin (allPackets s)×Fin (side s):=
  (finCongr (counts s).2.symm).trans finProdFinEquiv.symm

def rowSpin (s:ℕ) (e:Fin (edges s)):Bool:=
  let ⟨p,j⟩:=edgeLoc s e;let g:=rowTag (symbols s) 0 p j
  (physicalPins (a s) (k s) (symbols s) p g).1 ((rowSlots (a s) (symbols s) p g).symm ⟨j,rfl⟩)
def colSpin (s:ℕ) (e:Fin (edges s)):Bool:=
  let ⟨p,j⟩:=edgeLoc s e;let g:=colTag (symbols s) 0 p j;let r:=residue 0 j
  (physicalPins (a s) (k s) (symbols s) p g).2 ⟨r,(colSlots (a s) (symbols s) p g r).symm ⟨j,rfl,rfl⟩⟩

def records (s:ℕ):List Bool:=NativeGraphTrial.rawEdges id id (rowSpin s) (colSpin s)
def originalSource (s p:ℕ):Input:=RawFamily.binarySource (by decide:2≤252) (Reader.v2 s p) (records s)

theorem original_size (s p:ℕ):
    (originalSource s p).1=8*(edges s+p+edges s*((edges s).size+(edges s).size+2)+1):=by
  rw [originalSource,NativeGraphQuery.wire_size,records,NativeGraphTrial.raw_size]
  change 8*(0+edges s+p+_+1)=_;rw [Nat.zero_add]

theorem original_clock (s p c:ℕ) (hp:p≤c*edges s):
    (originalSource s p).1+1≤(16*c+48)*(edges s+1)^2:=by
  rw [original_size]
  have b:(edges s).size≤edges s:=Nat.size_le.mpr Nat.lt_two_pow_self
  have t:=Nat.mul_le_mul_left (edges s) b
  nlinarith only [hp,t,Nat.zero_le (edges s),Nat.zero_le c,Nat.zero_le (c*edges s^2),Nat.zero_le (c*edges s)]

theorem original_aggregation:
    ∃D:Decider,∃o:Fin D.k,∃compute:Input→Input,∃A d:ℕ,Preparation.PrintsWithin D o compute (fun N=>A*(N+1)^d) ∧
      ∀s p,Fields.bits (compute (originalSource s p))=
        NativeBinary.encode (width s p) (∑β:typedTable s,sourceValue s p β):=by
  obtain ⟨D,o,F,A,d,first,prep⟩:=Reader.reformatted
  obtain ⟨E,i,G,B,e,second,num⟩:=Machine.ordinary
  obtain ⟨C,j,both⟩:=PermissionExposedPairFilter.compose_poly first second
  refine ⟨_,_,G∘F,C,j,both,?_⟩;intro s p
  change Fields.bits (G (F (RawFamily.binarySource _ (Reader.v2 s p) (records s))))=_
  rw [prep]
  exact num s p (Polynomial.X:TruncatedProbeMenu.Base[X]) Polynomial.monic_X (n:=0) Polynomial.natDegree_X 1 (by decide)

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.original_aggregation
