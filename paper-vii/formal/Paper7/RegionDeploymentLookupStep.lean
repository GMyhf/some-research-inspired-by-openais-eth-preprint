import Paper7.RegionDeploymentKeys
import Paper7.NativeDfsFileCallback
/-! Ordinary, interruptible interface of an explicitly supplied local
region program. A real return either finishes the entry or requests a
successor and provides its saved continuation. The table reader supplies
the entire previously written signed integer, including occupied zeros. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def pack (U:ℕ) (bank_ cur:Word):Word:=pair (tally U) (pair bank_ cur)
def continued (context reply:Word):Word:=true::pair context reply
def began (req:Word):Word:=false::req
def stopWord (flag:Bool):Word:=if flag then [true] else []

structure Message (U:ℕ) where
  finish:Bool
  value:Word
  key:Key U

def Message.wire (m:Message U):Word:=
  pair (stopWord m.finish) (pair m.value (pair (tally m.key.vertex) m.key.ports))

structure LookupStep where
  U:ℕ
  sheet:Sheet U
  cur:Word
  op:Message U

namespace LookupStep
def state (s:LookupStep):Word:=pack s.U (bank s.sheet) s.cur
def input (s:LookupStep):Word:=false::s.state
def answer (s:LookupStep):Word:=s.op.wire
def saved (s:LookupStep):Word:=pair s.answer s.input
def next (s:LookupStep):Word:=pack s.U (bank s.sheet) (continued s.op.value (fetched s.op.key s.sheet))
def result (s:LookupStep):Word:=if s.op.finish then true::s.op.value else false::s.next

theorem pre:Prints input cur:=
  ((dropOne (fun _:LookupStep=>false) state).second).second

theorem post:Prints saved result:=by
  have msg:Prints saved answer:=(copy saved).first
  have snapshot:Prints saved state:=(copy saved).second.then_ (dropOne (fun _:LookupStep=>false) state)
  have U_:Prints saved (fun s=>tally s.U):=snapshot.first
  have store_:Prints saved (fun s=>bank s.sheet):=snapshot.second.first
  have val_:Prints saved (fun s=>s.op.value):=msg.second.first
  have name:Prints saved (fun s=>tally s.op.key.vertex):=msg.second.second.first
  have bits_:Prints saved (fun s=>s.op.key.ports):=msg.second.second.second
  have key_:=key_file U (fun s=>s.op.key) U_ name bits_
  have response:=lookup_file U (fun s=>s.op.key) sheet key_ store_
  have next_:Prints saved next:=U_.both (store_.both ((val_.both response).tag true))
  have chk:Prints saved (fun s=>stopWord s.op.finish):=msg.first
  apply (chk.ifEmpty (next_.tag false) (val_.tag true)).congr;intro s
  cases flag:s.op.finish <;> simp only [flag,result,stopWord,Bool.false_eq_true,if_false,if_true,List.length_nil,List.length_cons,Nat.zero_add,Nat.one_ne_zero]

theorem routine (D:Decider) (o:Fin D.k):∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀s:LookupStep,∀t W,
    FileCall.Returns D o (Fields.word s.cur) (Fields.word s.answer) t W →
    let P:=A*(s.input.length+s.answer.length+1)^e
    ∃u≤P+t,FileCall.Returns Z z (Fields.word s.input) (Fields.word s.result) u (P+W):=
  callback pre post D o

end LookupStep
end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.LookupStep.routine
