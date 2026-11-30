import Paper7.NativePacketPublicSource
import Paper7.NativeBinaryThresholdDigits
import Paper7.NativePublicBinaryField

/-! The private source contains exactly the old fixed-length choice
blocks and the fresh threshold bits. Flattening and threshold reversal
are bijections, including zero-length blocks. -/
namespace Paper7.NativePacketPrivateBits
open NativeBinary NativeMoment

def flatten (u:Fin M→Fin h→Bool):Fin (M*h)→Bool:=fun j=>
  u (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

def bits (u:Fin M→Fin h→Bool) (y:Fin w→Bool):Fin (M*h+w)→Bool:=
  Fin.append (flatten u) (fun i=>y i.rev)

def equivalent (M h w:ℕ):((Fin M→Fin h→Bool)×(Fin w→Bool))≃(Fin (M*h+w)→Bool) where
  toFun u:=bits u.1 u.2
  invFun f:=(fun i j=>f (Fin.castAdd w (finProdFinEquiv (i,j))),fun j=>f (Fin.natAdd (M*h) j.rev))
  left_inv u:=by
    apply Prod.ext
    · funext i j
      simp only [bits,Fin.append_left,flatten,Equiv.symm_apply_apply]
    · funext j
      simp only [bits,Fin.append_right,Fin.rev_rev]
  right_inv f:=by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [bits,Fin.append_left,flatten]
      exact congrArg (fun x=>f (Fin.castAdd w x)) (finProdFinEquiv.apply_symm_apply j)
    · intro j
      simp only [bits,Fin.append_right,Fin.rev_rev]

theorem word (u:Fin h→Bool):(BitStream.low h (FiniteThreshold.number u) []).reverse=List.ofFn u:=by
  rw [number_low,NativePublicBinary.reverse_ofFn]
  simp only [Fin.rev_rev]

theorem flattened (u:Fin M→Fin h→Bool):
    List.ofFn (flatten u)=indexFile h M (natFile (fun i=>FiniteThreshold.number (u i))):=by
  have indexed:List.ofFn (flatten u)=(List.ofFn (fun i=>List.ofFn (u i))).flatten:=by
    rw [List.ofFn_mul]
    congr 2
    funext i
    congr 1
    funext j
    have at_: (⟨i.val*h+j.val,by have:=i.isLt;have:=j.isLt;nlinarith⟩:Fin (M*h))=finProdFinEquiv (i,j):=by
      apply Fin.ext
      change i.val*h+j.val=j.val+h*i.val
      ring
    rw [at_]
    simp only [flatten,Equiv.symm_apply_apply]
  rw [indexed,indexFile,blocks,←WordSimulation.MultiTape.UniformTableau.index_range,List.flatMap_map]
  rw [List.ofFn_eq_map]
  change (List.finRange M).flatMap (fun i=>List.ofFn (u i))=_
  apply congrArg (List.flatMap · (List.finRange M))
  funext i
  rw [natFile,dif_pos i.isLt,word]

theorem file (u:Fin M→Fin h→Bool) (y:Fin w→Bool):
    List.ofFn (bits u y)=indexFile h M (natFile (fun i=>FiniteThreshold.number (u i)))++
      BitStream.low w (FiniteThreshold.number y) []:=by
  rw [bits,List.ofFn_fin_append,flattened,number_low]

#print axioms equivalent
#print axioms file
end Paper7.NativePacketPrivateBits
