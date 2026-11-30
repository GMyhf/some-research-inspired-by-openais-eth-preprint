import CP131.DiagonalRawHeaders

set_option maxHeartbeats 1800000
namespace Paper7.CP131.DiagonalRaw
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal PermissionDiagonalSource
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

noncomputable def reply {n : Nat} (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool) :
    FinitePrecision.Word (sourceWidth (CNFCloning.encode F) (n+1) p H dt) :=
  if full then PermissionDiagonalProbe.probe (CNFCloning.encode F) (n+1) _ else word (CNFCloning.encode F) (n+1) _ rank

noncomputable def returned {n : Nat} (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool) :=
  NativeBinary.encode _ (reply F rank p H dt full)

noncomputable def receiverInput {n : Nat} (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool) :=
  (actual F p H dt full).pack (returned F rank p H dt full)

noncomputable def output {n : Nat} (F : CNF (Fin n)) := Fields.word (BitStream.low (n+1)
  (Fintype.card {x:Fin n→Bool // Holds F x}) [])

theorem frameReadback {n : Nat} (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool)
    (charged : n≤(PermissionIndexedFile.write F).length) (three : ∀q∈F,q.length≤3) :
    replyFile (PermissionIndexedFile.write F) (returned F rank p H dt full) p H dt full=
      some (receiverInput F rank p H dt full) := by
  rw [replyFile,parsed F p H dt full charged three,exactHeader]
  simp only [bind,Option.bind_some]
  rw [if_pos (by exact NativeBinary.encode_length _)]
  rfl

private noncomputable def coreArg {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
    (n rank p H dt : Nat) (full:Bool) : Input :=
  let G := CNFCloning.encode F
  let j := n+1
  let w := sourceWidth G j p H dt
  if full then PermissionLucasPort.input w (n+2) (k₀ G j) (PermissionDiagonalProbe.exterior G j w+b₃ G j w)
      (b₅ G j) 0 (PermissionUniversalAugmentedSize.old G) n (PermissionDiagonalProbe.probe G j w)
    else PermissionLucasPort.input w (n+2) (k₀ G j) (b₃ G j w) (b₅ G j) 0 (PermissionUniversalAugmentedSize.old G) n (word G j w rank)

private theorem coreRead {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (f:Input→Input)
    (uses:PermissionLucasPort.Reads f) (n rank p H dt:Nat) (full:Bool) (hc:Fintype.card V=n) :
    Fields.bits (f (coreArg F n rank p H dt full))=BitStream.low (n+1) (Fintype.card {x:V→Bool // Holds F x}) [] := by
  subst n
  cases full with
  | false => exact PermissionLucasDiagonal.child F f uses rank p H dt
  | true => exact PermissionLucasDiagonal.probe F f uses p H dt

theorem readbackValue {n : Nat} (F : CNF (Fin n)) (f : Input→Input) (uses : PermissionLucasPort.Reads f)
    (rank p H dt : Nat) (full : Bool) : f (receiverInput F rank p H dt full)=output F := by
  have result : Fields.bits (f (receiverInput F rank p H dt full))=Fields.bits (output F) := by
    rw [output,Fields.bits_word]
    have eq : receiverInput F rank p H dt full=coreArg F n rank p H dt full := by
      cases full <;> rfl
    rw [eq]
    exact coreRead F f uses n rank p H dt full (Fintype.card_fin n)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word result).trans (Fields.word_bits _))

/-- This is a same-run time/contents/reset theorem for the actual return
transducer, independent of how long the specified forward stages take. -/
theorem receiver : ∃D:Decider, ∃o:Fin D.k, ∃A e:Nat,
    ∀{n:Nat} (F:CNF (Fin n)) (rank p H dt:Nat) (full:Bool),
    let w := sourceWidth (CNFCloning.encode F) (n+1) p H dt
    let arg := receiverInput F rank p H dt full
    arg.1 ≤ (72*w+2*n+2)*8 ∧ (output F).1=n+1 ∧
      Decoder.At D o arg (output F) (A*(arg.1+1)^e) := by
  obtain ⟨D,o,f,A,e,steps,uses⟩ := PermissionLucasPort.ordinary
  refine ⟨D,o,A,e,?_⟩
  intro n F rank p H dt full
  let G := CNFCloning.encode F
  let j := n+1
  let w := sourceWidth G j p H dt
  let arg := receiverInput F rank p H dt full
  have len : (output F).1=n+1 := by change (BitStream.low (n+1) _ []).length=_;rw [BitStream.low_length];rfl
  have fee := PermissionLucasDiagonalFee.fee G j n p H dt (reply F rank p H dt full) full
  have cap : arg.1≤(72*w+2*n+2)*8 := fee
  have run := steps arg
  rw [show f arg=output F from readbackValue F f uses rank p H dt full] at run
  exact ⟨cap,len,run⟩

/-- Fully linked *conditional* clock. The hypotheses are ordinary-machine
`At` certificates for three real byte-producing stages. They deliberately
expose the unresolved uniform realizations of the query and join stages. -/
theorem chargedStages : ∃R:Decider, ∃ro:Fin R.k, ∃A e:Nat,
    ∀(S E J:Decider) (so:Fin S.k) (eo:Fin E.k) (jo:Fin J.k) {n:Nat} (F:CNF (Fin n))
      (rank p H dt:Nat) (full:Bool) (query delivered:Input) (ts te tj:Nat),
      let raw:=Fields.word (PermissionIndexedFile.write F)
      let arg:=receiverInput F rank p H dt full
      Decoder.At S so raw query ts → Decoder.At E eo query delivered te → Decoder.At J jo delivered arg tj →
      Decoder.At (call (call (call S so E) (slot so eo) J) (slot (slot so eo) jo) R)
        (slot (slot (slot so eo) jo) ro) raw (output F) (ts+1+te+1+tj+1+A*(arg.1+1)^e) := by
  obtain ⟨R,ro,A,e,run⟩ := receiver
  refine ⟨R,ro,A,e,?_⟩
  intro S E J so eo jo n F rank p H dt full query delivered ts te tj raw arg send eval join
  exact Decoder.thenAt (Decoder.thenAt (Decoder.thenAt send eval) join) (run F rank p H dt full).2.2

def singleton : CNF (Fin 3) := [[(0,true)]]

theorem smallAndUnused : (PermissionIndexedFile.parse (PermissionIndexedFile.write singleton)).isSome=true ∧
    (fromSigned (PermissionIndexedFile.write singleton) 0 0 0 false).isSome=true ∧
    (Fintype.card {x:Fin 3→Bool // Holds singleton x})=4 := by
  have source := PermissionIndexedFile.read singleton []
  rw [List.append_nil] at source
  refine ⟨by rw [source];rfl,?_,?_⟩
  · rw [parsed singleton 0 0 0 false (by rw [PermissionIndexedFile.length];change 3≤3*_+1+1+1*(_+2);omega) (by simp [singleton])];rfl
  · classical
    let e : {x:Fin 3→Bool // Holds singleton x} ≃ (Fin 2→Bool) :=
      {toFun := fun x i=>x.val i.succ,
       invFun := fun x=>⟨Fin.cons (α:=fun _:Fin 3=>Bool) true x,by simp [singleton,Holds,clauseValue,literalValue]⟩,
       left_inv := by
         intro x;apply Subtype.ext;funext i
         change Fin.cons (α:=fun _:Fin 3=>Bool) true (fun j : Fin 2=>x.val j.succ) i=x.val i
         refine Fin.cases (motive:=fun u : Fin 3=>Fin.cons (α:=fun _:Fin 3=>Bool) true (fun j : Fin 2=>x.val j.succ) u=x.val u) ?_ (fun _=>rfl) i
         change true=x.val 0
         have hx := x.property [(0,true)] (by simp [singleton])
         exact (by simpa [clauseValue,literalValue] using hx : x.val 0=true).symm,
       right_inv := fun _=>rfl}
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    decide

theorem malformed : fromSigned [] 0 0 0 false=none ∧ fromSigned [true] 0 0 0 false=none ∧
    fromSigned (PermissionIndexedFile.write singleton ++ [false]) 0 0 0 false=none := by
  refine ⟨rfl,rfl,?_⟩
  simp [fromSigned, PermissionIndexedFile.read]

end Paper7.CP131.DiagonalRaw
#print axioms Paper7.CP131.DiagonalRaw.frameReadback
#print axioms Paper7.CP131.DiagonalRaw.readbackValue
#print axioms Paper7.CP131.DiagonalRaw.receiver
#print axioms Paper7.CP131.DiagonalRaw.chargedStages
#print axioms Paper7.CP131.DiagonalRaw.smallAndUnused
#print axioms Paper7.CP131.DiagonalRaw.malformed
