import Paper7.CircuitBlocksLocalIteration
import Paper7.CircuitBlocksBoundaryRawTopology
import Paper7.QuadraticVerifierPhysicalOutputWord

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def query (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):List Bool:=
  sourceFile O p o++(Code.field (Code.width w g) j.val++List.ofFn Y)
def preamble (L:ℕ):List Bool:=[false]++Fields.unary L
def seed (w:ℕ) (raw:List Bool):List Bool:=(preamble (w+1)++List.replicate (w+1) false)++raw

theorem header_length (L:ℕ):(preamble L).length=L+2:=by simp [preamble,Fields.unary]

theorem packed_header (w:ℕ) (raw:List Bool):
    let m:=memory (seed w raw);let L:=w+1
    m 0=false ∧ view m 1 (L+1)=Fields.unary L ∧ Number m (L+2) L 0 ∧
    ∀i:ℕ,m (L+2+L+i:ℕ)=memory raw i:=by
  let L:=w+1;let pre:=preamble L;let z:=List.replicate L false;let prefix_:=pre++z
  let m:=memory (seed w raw)
  have preLen:pre.length=L+2:=header_length L
  have zeroLen:z.length=L:=List.length_replicate
  have base:prefix_.length=L+2+L:=by rw [show prefix_.length=pre.length+z.length from List.length_append,preLen,zeroLen]
  have initial:agree pre.length m (memory pre):=fun i hi=>(Emit.source_prefix prefix_ raw i (by rw [base];omega)).trans (Emit.source_prefix pre z i hi)
  have first:m 0=false:=by
    have one:=initial 0 (by omega)
    exact one.trans (by exact memory_at pre ⟨0,by omega⟩)
  have bits:view m 1 (L+1)=Fields.unary L:=by
    have size:(Fields.unary L).length=L+1:=by simp [Fields.unary]
    have original:view (memory pre) 1 (L+1)=Fields.unary L:=by
      have rest:=(view_split (memory pre) 0 [false] (Fields.unary L) (memory_view pre)).2
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,size] using rest
    exact (view_stable _ _ _ _ _ initial (by omega)).trans original
  have count_:Number m (L+2) L 0:=by
    intro i;have lt:=i.isLt
    have eq:=PermissionExposedOriginalCount.appended pre z i.val
    have slot:memory z i.val=false:=by rw [memory_at z ⟨i.val,by omega⟩];simp [z]
    rw [preLen,slot] at eq
    have stay:=Emit.source_prefix prefix_ raw (L+2+i.val) (by rw [base];omega)
    exact (stay.trans eq).trans (by simp)
  exact ⟨first,bits,count_,fun i=>by simpa only [base] using PermissionExposedOriginalCount.appended prefix_ raw i⟩

structure Supplied (z:Area ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (m:ℤ→Bool):Prop where
  stopped:m 0=false
  header:view m 1 (z.word+1)=Fields.unary z.word
  native_:∀i,i<(sourceFile O p o).length → m (z.origin+i:ℕ)=memory (sourceFile O p o) i
  ports:∀i:Fin (arity O p j),m (z.origin+(z.port+i.val):ℕ)=Y i
  live:Live z (hidden O p j) (tally O p j o Y 0) 0 m m

theorem initial (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):
    Supplied (board O p o) O p j o Y (memory (seed w (query O p j o Y))):=by
  let src:=sourceFile O p o;let id_:=Code.field (Code.width w g) j.val;let ps:=List.ofFn Y
  let Q:=query O p j o Y;let z:=board O p o;let m:=memory (seed w Q)
  obtain ⟨clear_,header,count_,raw⟩:=packed_header w Q
  have idLen:id_.length=Code.width w g:=Code.field_length ..
  have arLen:ps.length=arity O p j:=List.length_ofFn
  have at_:z.port=src.length+id_.length:=by change src.length+Code.width w g=src.length+id_.length;rw [idLen]
  have source (i:ℕ) (hi:i<src.length):m (z.origin+i:ℕ)=memory src i:=(raw i).trans (Emit.source_prefix src (id_++ps) i hi)
  have yBits (i:Fin (arity O p j)):m (z.origin+(z.port+i.val):ℕ)=Y i:=by
    rw [at_,Nat.add_assoc];apply (raw _).trans
    exact (PermissionExposedOriginalCount.appended src (id_++ps) (id_.length+i.val)).trans
      ((PermissionExposedOriginalCount.appended id_ ps i.val).trans (by rw [memory_at ps ⟨i.val,by simpa only [arLen] using i.isLt⟩];simp [ps]))
  have a:arity O p j≤w+g:=Ordinal.bound _ _
  have len:Q.length=z.port+arity O p j:=by change (src++(id_++ps)).length=_;rw [List.length_append,List.length_append,at_,arLen];omega
  have mask_:Number m (z.origin+z.mask) (hidden O p j) 0:=by
    intro i;rw [Nat.add_assoc];apply (raw _).trans
    have k:z.mask=z.port+(w+g):=rfl
    exact (memory_blank Q _ (Or.inr (by rw [len];omega))).trans (by simp)
  have zero:tally O p j o Y 0=0:=by simp [tally]
  exact ⟨clear_,header,source,yBits,⟨by rw [zero];exact count_,mask_,fun _ _ _ _ _=>rfl⟩⟩

theorem exported (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (n x:ℕ)
    (m:ℤ→Bool) (state:Live (board O p o) (hidden O p j) n x m (memory (seed w (query O p j o Y)))):
    let L:=w+1;view m 1 (L+1+L)=Exported.word (BitStream.low L n []):=by
  let z:=board O p o;let L:=w+1;let m0:=memory (seed w (query O p j o Y))
  have l:z.word=L:=rfl;have a:z.acc=L+2:=rfl;have d:z.origin=z.acc+z.word:=rfl
  change Live z _ _ _ _ m0 at state
  have hdr:view m 1 (L+1)=Fields.unary L:=by
    have eq:view m 1 (L+1)=view m0 1 (L+1):=view_congr _ _ _ _ (by
      intro i hi;exact state.keep _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
    exact eq.trans (packed_header w _).2.1
  have num:view m (1+(L+1)) L=BitStream.low L n []:=by
    have eq:1+(L+1)=z.acc:=by omega
    rw [eq];apply (bit_view ..).2;exact state.counter
  change view m 1 (L+1+L)=Exported.word (BitStream.low L n [])
  rw [view_append,hdr,num];simp only [Exported.word,BitStream.low_length,List.length_nil,Nat.add_zero]

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.initial
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.exported

