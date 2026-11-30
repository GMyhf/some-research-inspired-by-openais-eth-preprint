import Paper7.WordMultiTapeRules

/-! Finite rectangular loops generate the actual local constraints for
a clock step. An enabled tape head forces the read, the finite transition
table forces each command bit, and the selected head and direction force
all new head flags as well as the written or retained symbol bits. -/
namespace Paper7.WordSimulation.MultiTape.Rules
open DefinitionalCNF DNNF.OrdinaryFile.Writer
variable {X : Type} {q k B N : ℕ}

structure Ports (X : Type) (q k B N : ℕ) where
  old : Window q k B N→X
  new : Window q k B N→X
  read : Fin k×Fin B→X
  command : Answer q k B→X

def Ports.key (p : Ports X q k B N) : Query q k B→X := Sum.elim (fun i=>p.old (.inl i)) p.read

def readRules (p : Ports X q k B N) := loop k (fun j=>loop N (fun i=>loop B (fun h=>
  [Rule.mk [(p.old (.inr (.inl (j,i))),true)] (p.read (j,h)) (.inl (p.old (.inr (.inr ((j,i),h)))))])))

def keyGuard (p : Ports X q k B N) (a : Fin (2^(q+k*B))) :=
  List.ofFn (fun i : Fin (q+k*B)=>(p.key ((queryCode q k B).symm i), valueBits a i))

def commandRules (M : Machine q k B) (p : Ports X q k B N) :=
  loop (2^(q+k*B)) (fun a => each (answerCode q k B) (fun z=>
    [Rule.mk (keyGuard p a) (p.command z) (.inr (actionBits (result M a) z))]))

def controlRules (p : Ports X q k B N) := loop q (fun i=>
  [Rule.mk [] (p.new (.inl i)) (.inl (p.command (.inl (.inl i))))])

def headRules (p : Ports X q k B N) := loop k (fun j=>loop N (fun src=>loop 3 (fun d=>loop N (fun dest=>
  [Rule.mk [(p.old (.inr (.inl (j,src))),true),(p.command (.inr (j,d)),true)]
    (p.new (.inr (.inl (j,dest)))) (.inr (decide ((src.val:ℤ)+displacement d=dest.val)))]))))

def dataRules (p : Ports X q k B N) := loop k (fun j=>loop N (fun i=>loop B (fun h=>
  [Rule.mk [(p.old (.inr (.inl (j,i))),true)] (p.new (.inr (.inr ((j,i),h)))) (.inl (p.command (.inl (.inr (j,h))))),
   Rule.mk [(p.old (.inr (.inl (j,i))),false)] (p.new (.inr (.inr ((j,i),h)))) (.inl (p.old (.inr (.inr ((j,i),h)))))])))

def clockRules (M : Machine q k B) (p : Ports X q k B N) := readRules p++commandRules M p++controlRules p++headRules p++dataRules p

theorem reads_ok (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈readRules p,Good v r) ↔ ∀j i h,v (p.old (.inr (.inl (j,i))))=true →
      v (p.read (j,h))=v (p.old (.inr (.inr ((j,i),h)))) := by
  simp [readRules,loop_all,Good,value]

theorem key_ok (p : Ports X q k B N) (v : X→Bool) (a : Fin (2^(q+k*B))) :
    (∀l∈keyGuard p a,v l.1=l.2) ↔ code (v ∘ p.key)=a := by
  have G (i : Fin (q+k*B)) : valueBits (code (v ∘ p.key)) i = v (p.key ((queryCode q k B).symm i)) :=
    bitWord_digit _ i
  constructor
  · intro h
    apply valueBits_inj _
    exact funext (fun i=>(G i).trans (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  · rintro rfl l mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact (G i).symm

theorem command_ok (M : Machine q k B) (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈commandRules M p,Good v r) ↔ v ∘ p.command=actionBits (result M (code (v ∘ p.key))) := by
  simp only [commandRules,loop_all,each_all,List.mem_singleton,forall_eq,Good,value,Sum.elim_inr,key_ok]
  constructor
  · intro h
    exact funext (fun i=>h _ i rfl)
  · rintro h a i rfl
    exact congrFun h i

theorem control_ok (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈controlRules p,Good v r) ↔ ∀ i,v (p.new (.inl i))=v (p.command (.inl (.inl i))) := by
  simp [controlRules,loop_all,Good,value]

theorem head_ok (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈headRules p,Good v r) ↔ ∀j src d dest,v (p.old (.inr (.inl (j,src))))=true →
      v (p.command (.inr (j,d)))=true → v (p.new (.inr (.inl (j,dest))))=
        decide ((src.val:ℤ)+displacement d=dest.val) := by
  simp [headRules,loop_all,Good,value]

theorem data_ok (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈dataRules p,Good v r) ↔ ∀j i h,
      (v (p.old (.inr (.inl (j,i))))=true → v (p.new (.inr (.inr ((j,i),h))))=v (p.command (.inl (.inr (j,h))))) ∧
      (v (p.old (.inr (.inl (j,i))))=false → v (p.new (.inr (.inr ((j,i),h))))=v (p.old (.inr (.inr ((j,i),h))))) := by
  simp [dataRules,loop_all,Good,value]

theorem clock_ok (M : Machine q k B) (p : Ports X q k B N) (v : X→Bool) :
    (∀r∈clockRules M p,Good v r) ↔
      (∀r∈readRules p,Good v r) ∧ (∀r∈commandRules M p,Good v r) ∧ (∀r∈controlRules p,Good v r) ∧
      (∀r∈headRules p,Good v r) ∧ (∀r∈dataRules p,Good v r) := by
  simp [clockRules,List.mem_append,or_imp,forall_and]

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.command_ok
#print axioms Paper7.WordSimulation.MultiTape.Rules.clock_ok
