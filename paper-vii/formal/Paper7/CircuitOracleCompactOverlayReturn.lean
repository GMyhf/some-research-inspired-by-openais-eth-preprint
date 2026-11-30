import Paper7.CircuitOracleCompactOverlayFile
import Paper7.OracleOutputHome

namespace Paper7.CircuitLanguages.Relativized.Overlay
open WordSimulation.MultiTape Preparation Preparation.FamilyFile.Home ReductionLanguages

def filled (M : Relativized.Machine q k) (src dst : Fin k):=Postprocess.machine M (worker src dst) (fun _=>false) 0
def homed (M : Relativized.Machine q k) (src dst : Fin k):=OutputHome.machine (filled M src dst) dst

theorem printed (M : Relativized.Machine q k) (src dst : Fin k) (dif:src≠dst) (A : Word→Bool) (x : Input)
    (t n : ℕ) (xs : List Bool) (le:xs.length≤n)
    (halt:M.command (M.execute A 0 (M.initial x) t)=.halt)
    (a:(M.execute A 0 (M.initial x) t).head src=0) (b:(M.execute A 0 (M.initial x) t).head dst=0)
    (source:(M.execute A 0 (M.initial x) t).tape src=clean xs)
    (dest:(M.execute A 0 (M.initial x) t).tape dst=clean (List.replicate n false)):
    ∃τ≤t+2*n+4,let P:=homed M src dst;let S:=P.execute A 0 (P.initial x) τ
    P.command S=.halt ∧ S.head dst=0 ∧ S.tape dst=clean (xs++List.replicate (n-xs.length) false):=by
  let C:=M.execute A 0 (M.initial x) t
  let D:=filled M src dst
  let ys:=xs++List.replicate (n-xs.length) false
  have len:ys.length=n:=by simp only [ys,List.length_append,List.length_replicate];omega
  obtain ⟨done,head,file⟩:=executed C src dst dif xs n le a b source dest
  obtain ⟨s,hs,finish,path⟩:=Postprocess.completed M (worker src dst) (fun _=>false) 0 A x t n halt done
  have exactHead:(D.execute A 0 (D.initial x) s).head dst=ys.length:=by dsimp only [D,filled];rw [path,len];exact head
  have exactTape:(D.execute A 0 (D.initial x) s).tape dst=clean ys:=by dsimp only [D,filled];rw [path];exact file
  obtain ⟨τ,limit,stop,home,tapes⟩:=OutputHome.rewound D dst A x s ys finish exactHead (fun z j=>congrFun (congrFun exactTape z) j)
  rw [len] at limit
  exact ⟨τ,by omega,stop,home,(congrFun tapes dst).trans exactTape⟩

end Paper7.CircuitLanguages.Relativized.Overlay
#print axioms Paper7.CircuitLanguages.Relativized.Overlay.printed

