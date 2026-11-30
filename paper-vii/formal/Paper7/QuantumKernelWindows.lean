import Paper7.QuantumKernelMedia
import Paper7.AlgebraPermissionExposedInputFile

/-! Positions on the single, actually built query medium. Incidence, mask,
port, matrix and literal windows all read the bytes of the same file. -/
set_option maxRecDepth 16384
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumLocalArchive QuantumMatrixBlocks
open QuantumGateLiterals NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree
theorem at_file (pre xs tail:List Bool) (j:ℕ) (ok:j<xs.length):
    memory (pre++(xs++tail)) (pre.length+j:ℕ)=memory xs j:=by
  have total:pre.length+j<(pre++(xs++tail)).length:=by simp only [List.length_append];omega
  rw [memory_at _ ⟨_,total⟩,memory_at _ ⟨_,ok⟩]
  simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem_append_left ok]
theorem window (pre xs tail:List Bool) (a w:ℕ) (fit:a+w≤xs.length):
    view (memory (pre++(xs++tail))) (pre.length+a) w=view (memory xs) a w:=by
  rw [view_ofFn,view_ofFn];congr 1;funext j;rw [Nat.add_assoc]
  exact at_file pre xs tail _ (by have h:=j.isLt;omega)
theorem file_size (F:Family 1) (K:Term 1) (i:Source):(file F K i).length=K.eval (fun _:Fin 1=>length i):=by
  simp only [file,NativeFamilyWindowFile.cells,List.length_map,List.length_range]
def Query.m (q:Query s):=memory q.medium
def Query.pMask (q:Query s):=(ranks q.i).length
def Query.pSpin (q:Query s):=q.pMask+q.i.n
def Query.pMat (q:Query s):=q.pSpin+edges s q.i
def Query.pGate (q:Query s):=q.pMat+(matrices q.i).length
theorem mask_size (q:Query s):q.mask.length=q.i.n:=List.length_ofFn
theorem port_size (q:Query s):q.ports.length=edges s q.i:=List.length_ofFn
theorem medium_size (q:Query s):q.medium.length=q.pGate+(gates q.i).length:=by
  simp only [Query.medium,List.length_append,mask_size,port_size,Query.pGate,Query.pMat,Query.pSpin,Query.pMask];omega
theorem ready (q:Query s):QuantumEndpointScan.Ready q.i.gs (length q.i) q.medium.length q.m:=by
  have r:=QuantumLocalArchive.rank_ q.i
  have size:=(file_size QuantumEndpointBank.shared QuantumEndpointBank.bound q.i)
  change (ranks q.i).length=_ at size
  apply QuantumMeasuredFlags.transfer r
  · rw [←size];simp only [Query.medium,List.length_append];omega
  · intro j j_;have good:j<(ranks q.i).length:=size.symm ▸ j_
    simpa only [List.nil_append,List.length_nil,Nat.zero_add] using
      at_file [] (ranks q.i) (q.mask++(q.ports++(matrices q.i++gates q.i))) j good
theorem masking (q:Query s) (i:Fin q.i.n):q.m (q.pMask+i.val:ℕ)=decide (i∈q.i.J):=by
  have h:=at_file (ranks q.i) q.mask (q.ports++(matrices q.i++gates q.i)) i.val ((mask_size q).symm ▸ i.isLt)
  rw [memory_at q.mask ⟨_,(mask_size q).symm ▸ i.isLt⟩] at h
  simpa only [Query.m,Query.medium,Query.pMask,Query.mask,QuantumMeasuredSource.bits,List.get_eq_getElem,List.getElem_ofFn] using h
theorem spins_ (q:Query s) (e:Fin (edges s q.i)):q.m (q.pSpin+e.val:ℕ)=q.full (!q.isLeft) e:=by
  let pre:=ranks q.i++q.mask
  have len:pre.length=q.pSpin:=by simp only [pre,List.length_append,mask_size,Query.pSpin,Query.pMask]
  have h:=at_file pre q.ports (matrices q.i++gates q.i) e.val ((port_size q).symm ▸ e.isLt)
  rw [len,memory_at q.ports ⟨_,(port_size q).symm ▸ e.isLt⟩] at h
  simpa only [pre,Query.m,Query.medium,List.append_assoc,Query.ports,List.get_eq_getElem,List.getElem_ofFn] using h
theorem matrix_word (q:Query s) (t:Fin q.i.gs.length) (i:Fin q.i.n) (y x:Bool) (j:Fin 4):
    let w:=QuantumMatrixPass.width (length q.i);let a:=QuantumMatrixPass.result (length q.i) t i
    view q.m (q.pMat+(a+QuantumMatrixProgram.position y x j*w)) w=
      encode w (QuantumPolynomial.coords (((prepared (q.i.gs.take (t.val+1)) q.i.x).2.mat i) y x) j:FinitePrecision.Word w):=by
  let pre:=ranks q.i++q.mask++q.ports;let l:=length q.i;let w:=QuantumMatrixPass.width l;let a:=QuantumMatrixPass.result l t i
  have len:pre.length=q.pMat:=by simp only [pre,List.length_append,mask_size,port_size,Query.pMat,Query.pSpin,Query.pMask]
  have size:=(file_size QuantumMatrixPass.fileProgram (QuantumMatrixPass.limit QuantumMatrixPass.L) q.i)
  change (matrices q.i).length=_ at size
  have fit:a+16*w≤(matrices q.i).length:=size.symm ▸ QuantumMatrixPass.span_ q.i.gs q.i.x q.i.z t i
  have h:=window pre (matrices q.i) (gates q.i) (a+QuantumMatrixProgram.position y x j*w) w (by have block:=in_block w y x j;omega)
  rw [len] at h;apply Eq.trans _ (QuantumLocalArchive.matrix_ q.i t i y x j)
  simpa only [pre,Query.m,Query.medium,List.append_assoc] using h
theorem gate_word (q:Query s) (t:Fin q.i.gs.length) (i j:Fin q.i.n) (h:i≠j) (g:Double)
    (current:q.i.gs[t.val]?=some (.double i j h g)) (a b c d:Bool) (z:Fin 4):
    let addr:=QuantumPairTable.first_ (length q.i) t+3+pairPos a b c d z*3
    view q.m (q.pGate+addr) 3=encode 3 (QuantumPolynomial.coords (QuantumGates.pair g (a,b) (c,d)) z:FinitePrecision.Word 3):=by
  let pre:=ranks q.i++q.mask++q.ports++matrices q.i;let l:=length q.i
  have len:pre.length=q.pGate:=by simp only [pre,List.length_append,mask_size,port_size,Query.pGate,Query.pMat,Query.pSpin,Query.pMask]
  have size:=(file_size QuantumPairTable.data (QuantumPairTable.top (.var 0)) q.i)
  change (gates q.i).length=QuantumPairTable.first_ l (l+1) at size
  have cap:t.val≤l:=t.isLt.le.trans (QuantumMatrixPass.bounds q.i.gs q.i.x q.i.z).2
  have fit:=QuantumPairTable.space l t.val a b c d z
  change l+200*t.val+3+pairPos a b c d z*3+3 ≤ l+200*(t.val+1) at fit
  have h':=window pre (gates q.i) [] (QuantumPairTable.first_ l t+3+pairPos a b c d z*3) 3 (by rw [size];unfold QuantumPairTable.first_;omega)
  rw [len] at h';apply Eq.trans _ (QuantumLocalArchive.gate_ q.i t i j h g current a b c d z)
  simpa only [pre,Query.m,Query.medium,List.append_nil,List.append_assoc] using h'
#print axioms ready
#print axioms gate_word
end Paper7.QuantumKernelRequest
end
