import Paper7.CircuitEncodingSolve
namespace Paper7.CircuitEncoding.Examples
open SharedCircuit Code Enumeration

def sparse : Circuit (Fin 40) :=
  let first := Program.empty.push (Op.binary (·&&·) (.inl 2) (.inl 30))
  let dead := first.push (.binary Bool.xor (.inl 7) (.inl 9))
  let top := dead.push (.constant true)
  ⟨4,top.push (.binary (·&&·) (.inr 0) (.inr 2)),.inr 0⟩

def direct : Circuit (Fin 7) := ⟨0,.empty,.inl 6⟩
def reject : Circuit (Fin 400) := ⟨1,Program.empty.push (.constant false),.inr 0⟩

def report (c : Circuit (Fin w)) :=
  let s := scan c
  let bits := write c
  let out := (countFile bits).getD []
  (bits.length,(used c).map Fin.val,(compact c).gates,s.calls,decision bits,out.length,value out)

#eval report sparse
#eval report direct
#eval report reject
#guard report sparse=(97,[2,30],3,4,some true,39,2^38)
#guard report direct=(17,[6],0,2,some true,7,2^6)
#guard report reject=(61,[],1,1,some false,1,0)
end Paper7.CircuitEncoding.Examples
