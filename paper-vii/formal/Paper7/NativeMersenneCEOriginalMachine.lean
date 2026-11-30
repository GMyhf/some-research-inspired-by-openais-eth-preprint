import Paper7.NativeMersenneCEOriginalTable
import Paper7.NativeMersenneMatchingFile
import Paper7.NativeGraphPhysicalPlacement

/-! From a matching's raw incidence and any pair of pin files the
ordinary label machine prints exactly the same graph-first placement.
The actual matching records with the subsequently chosen pins have
a second fixed ordinary machine returning their entire subtable sum. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphMeasure NativeGraphProgram NativeGraphTrial NativeGraphWriter NativePhysicalSlots.Packing
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial BigOperators

def records (s:ℕ) (Y X:Fin (Scale.edges s)→Bool):List Bool:=rawEdges id id Y X
def rawLayout (s:ℕ) (Y X:Fin (Scale.edges s)→Bool):Input:=
  RawFamily.binarySource (by decide:4≤252) (values (Scale.edges s) (Scale.edges s) (Scale.edges s) (Scale.a s)) (records s Y X)
def originalSource (s p:ℕ):Input:=
  RawFamily.binarySource (by decide:2≤252) (Reader.v2 s p) (records s (rowSpin s) (colSpin s))

theorem graph_printer:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A b:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^b) ∧
    ∀(s:ℕ) (Y X:Fin (Scale.edges s)→Bool),F (rawLayout s Y X)=layout id id (Scale.a s) Y X:=by
  obtain ⟨D,o,F,A,b,first_,prep⟩:=NativeGraphMeasure.output
  obtain ⟨M,m,G,C,d,later_,emit⟩:=physical (by decide:7≤252) whole bindLayout u end_
  obtain ⟨Z,z,clock⟩:=composed first_ later_
  refine ⟨call D o M,Preparation.slot o m,G∘F,Z,z,clock,?_⟩
  intro s Y X
  let E:=Scale.edges s;let a:=Scale.a s
  have small:W a≤E+1:=by
    have h:6*a≤Scale.rootLog s:=by change 6*(2*Scale.u s)≤131072*Scale.u s;omega
    change (2^6:ℕ)^a≤2^Scale.rootLog s+1;rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide:0<2) h).trans (Nat.le_succ _)
  have P:packets (chosenTag s)≤3*E:=by
    have fit:=Scale.counts s
    have b:Scale.allPackets s≤Scale.allPackets s*Scale.side s:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [packet_total];change _≤3*Scale.edges s;omega
  have pos:0<u.eval (widths E E E a):=by rw [show u.eval (widths E E E a)=sum_ E E E a from budget_ ..];unfold sum_;omega
  change G (F (RawFamily.binarySource (by decide:4≤252) (values E E E a) (rawEdges id id Y X)))=_
  rw [prep _ _ _ _ _ _ _ _ small]
  have out:Fields.bits (G (RawFamily.binarySource (by decide:7≤252) (widths E E E a) (rawEdges id id Y X)))=Fields.bits (layout id id a Y X):=
    (emit _ _ pos).trans (layout_bytes id id Y X small P)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word out).trans (Fields.word_bits _))

theorem original_aggregation:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A b:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^b) ∧
    ∀s p,Fields.bits (F (originalSource s p))=NativeBinary.encode (Scale.width s p)
      (∑β:Table s,sourceValue (FinitePrecision.Word (Scale.width s p)) s p β):=by
  obtain ⟨D,o,F,A,d,first_,prepare⟩:=Reader.reformatted
  obtain ⟨M,m,G,B,b,later_,compute⟩:=Machine.ordinary
  obtain ⟨C,c,clock⟩:=PermissionExposedPairFilter.compose_poly first_ later_
  refine ⟨_,_,G∘F,C,c,clock,?_⟩
  intro s p;change Fields.bits (G (F (RawFamily.binarySource _ (Reader.v2 s p) _)))=_
  rw [prepare]
  have sum_ :=(table s p).2.2.2.2.2.1
  have old:=(Scale.original_table s p).2.2.2.2.2.1
  exact (compute s p (Polynomial.X:TruncatedProbeMenu.Base[X]) Polynomial.monic_X (n:=0) Polynomial.natDegree_X 1 (by decide)).trans
    (congrArg (NativeBinary.encode (Scale.width s p)) (old.trans sum_.symm))

theorem original_size (s p:ℕ):(originalSource s p).1=(Scale.originalSource s p).1:=by
  rw [Scale.original_size,originalSource,NativeGraphQuery.wire_size,records,raw_size]
  change 8*(0+Scale.edges s+p+_+1)=_;rw [Nat.zero_add]

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.graph_printer
#print axioms Paper7.NativeMersenne.GraphFirst.original_aggregation
