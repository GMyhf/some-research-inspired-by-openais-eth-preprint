import Paper7.PrecisionTransportLiteralAddresses
import Paper7.NativeBooleanBinaryCode
import Paper7.NativeDfsFileArguments
import Paper7.NativeDfsLeafMaskFile

noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Literals
open NativeBoolean NativeBinary NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
def input (x:Bool×List Bool):Files.Word:=Files.pair [x.1] x.2
def spell (ops:List Op):Files.Word:=Fields.bits (BinaryCode.encode (file ops))
theorem appends (xs ys:List Op):spell (xs++ys)=spell xs++spell ys:=by simp only [spell,BinaryCode.bits_encoded,file,List.flatMap_append]
theorem physical:Prints input (fun x=>spell (code x.1 x.2)):=by
  let p:=copy input
  have d:=p.second.then_ (substitute (fun x:Bool×List Bool=>x.2) (fun b=>spell (digitStep b)))
  have sign:Prints input (fun x=>spell (signStep x.1)):=(NativeDfsLeaf.MaskFile.choose p.first (constant input (spell (signStep true))) (constant input (spell (signStep false)))).congr (fun x=>by cases x.1 <;>rfl)
  have pfx:=constant input (spell [.constant false])
  apply ((pfx.append d).append sign).congr;intro x
  rw [code,appends,appends]
  have middle (bs:List Bool):(bs.flatMap (fun b=>spell (digitStep b)))=spell (bs.flatMap digitStep):=by
    induction bs with
    | nil=>rfl
    | cons b bs ih=>rw [List.flatMap_cons,List.flatMap_cons,appends,ih]
  rw [middle]
end Paper7.NativeValueOracle.IntegerFiles.Literals
#print axioms Paper7.NativeValueOracle.IntegerFiles.Literals.physical
