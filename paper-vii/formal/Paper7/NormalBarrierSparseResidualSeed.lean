import Paper7.NormalBarrierSparseResidualPins
import Paper7.NativeMomentSource
import Paper7.CircuitBlocksBoundaryPrefix

namespace Paper7.NormalBarrier.SparseResidual
open LowWeight LowWeight.Physical CircuitEncoding NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree

def table (n:ℕ) (f:ℕ→Finset (Fin w)):=NativeMoment.blocks n (fun j=>asList (f j))
def file (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n:ℕ) (f:ℕ→Finset (Fin w)):List Bool:=
  sourceFile C++(asList Z++(asList O++table n f))
def init (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n:ℕ) (f:ℕ→Finset (Fin w)):=memory (false::false::file C Z O n f)
theorem table_size (n:ℕ) (f:ℕ→Finset (Fin w)):(table n f).length=n*w:=NativeMoment.blocks_length w n _ (fun _=>List.length_ofFn)
theorem file_size (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n:ℕ) (f:ℕ→Finset (Fin w)):
    (file C Z O n f).length=(sourceFile C).length+w+w+n*w:=by
  simp only [file,List.length_append,asList,List.length_ofFn,table_size];omega

theorem startup (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n:ℕ) (f:ℕ→Finset (Fin w)):
    let m:=init C Z O n f;let z:=2+(sourceFile C).length;let o:=z+w;let a:=o+w;let d:=a+w*n
    CodeReady C m ∧ WindowBits m z (indicator Z) ∧ WindowBits m o (indicator O) ∧
    (∀j<n,WindowBits m (a+w*j) (indicator (f j))) ∧ Scan.Mask d w m (List.replicate w false) ∧ m 0=false ∧ m 1=false:=by
  let L:=sourceFile C;let x:=file C Z O n f;let m:=init C Z O n f
  let z:=2+L.length;let o:=z+w;let a:=o+w;let d:=a+w*n;let rows_:=table n f
  have original:view m 2 x.length=x:=(view_split m 0 [false,false] x (memory_view _)).2
  obtain ⟨code,pair⟩:=view_split m 2 L (asList Z++(asList O++rows_)) original
  obtain ⟨zero,rest⟩:=view_split m z (asList Z) (asList O++rows_) pair
  have lenZ:(asList Z).length=w:=List.length_ofFn
  have lenO:(asList O).length=w:=List.length_ofFn
  rw [lenZ] at zero rest
  obtain ⟨one,values⟩:=view_split m o (asList O) rows_ rest
  rw [lenO] at one values
  refine ⟨?_,view_field m z w _ zero,view_field m o w _ one,?_,?_,rfl,rfl⟩
  · intro i hi
    change i<L.length at hi
    have got:=view_field m 2 L.length L.get (by simpa only [List.ofFn_get] using code) ⟨i,hi⟩
    change m (2+i:ℕ)=bit L i
    simpa only [bit,List.getElem?_eq_getElem hi,Option.getD_some,List.get_eq_getElem] using got
  · intro j hj
    exact view_field m (a+w*j) w (indicator (f j))
      (NativeMoment.blocks_field w n a j (fun i=>asList (f i)) (fun _=>List.length_ofFn) m hj values)
  · intro i _
    have len:x.length=L.length+w+w+n*w:=file_size ..
    have loc:d=2+x.length:=by dsimp only [d,a,o,z];rw [len,Nat.mul_comm n w];omega
    exact (memory_blank _ _ (Or.inr (by
      change ((false::false::x).length:ℤ)≤((d+i:ℕ):ℤ)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one];rw [loc];omega))).trans (bit_clear ..).symm

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.startup

