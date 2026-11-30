import Paper7.RegionDemandD2Complete
import Paper7.RegionDemandD1Install
/-! Assemble every D1, odd-prime, candidate-loop, integer and signed-root
handler before the input arrives, leaving a suffix for the region client. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Routines Frames D2Frames D1Frames

def slot (k:ℕ) (i:Fin 7):Fin (9+(7+k)):=Fin.natAdd 9 (Fin.castAdd k i)
def client {k:ℕ} (i:Fin k):Fin (9+(7+k)):=Fin.natAdd 9 (Fin.natAdd 7 i)

theorem install (tail:Fin k→Routine) (ext:Fin k):
    ∃ops:Fin (9+(7+k))→Routine,(∀j,ops (client j)=tail j) ∧
      Nonempty (Solver ops (slot k 0) (client ext)):=by
  let port:=slot k;let node:=Fin.castAdd (7+k) (0:Fin 9);let leaf:=Fin.castAdd (7+k) (1:Fin 9)
  obtain ⟨whole⟩:=batch_site (port 0) (port 1)
  obtain ⟨loop_⟩:=loop_site (port 1) (port 2)
  obtain ⟨check⟩:=branch_site (port 3)
  obtain ⟨gate⟩:=candidate_site (port 3) (port 4)
  obtain ⟨pr⟩:=prime_site (port 5)
  obtain ⟨raw⟩:=raw_site (port 5) node
  obtain ⟨convert⟩:=signed_root (client ext) (port 6)
  let phases:Fin 7→Routine:=![whole.routine,loop_.routine,check.routine,gate.routine,pr.routine,raw.routine,convert.routine]
  let more:Fin (7+k)→Routine:=Fin.addCases phases tail
  obtain ⟨ops,out,⟨c⟩⟩:=D1Frames.install more (Fin.castAdd k (6:Fin 7)) 1
  have native (i:Fin 7):ops (port i)=phases i:=(out _).trans (Fin.addCases_left ..)
  have extra (i:Fin k):ops (client i)=tail i:=(out _).trans (Fin.addCases_right ..)
  let b:BatchCode ops (port 0) (port 1) (port 2) (port 3) (port 4):=
    ⟨whole,native 0,loop_,native 1,check,native 2,gate,native 3⟩
  let r:PrimeCode ops (port 4) (port 5) node leaf (port 6) (client ext):=
    ⟨pr,native 4,raw,native 5,c,convert,native 6⟩
  exact ⟨ops,extra,⟨⟨port 1,port 2,port 3,port 4,port 5,node,leaf,port 6,b,r⟩⟩⟩

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.install
