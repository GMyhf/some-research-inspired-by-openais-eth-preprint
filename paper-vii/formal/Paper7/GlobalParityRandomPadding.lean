import Paper7.GlobalParityExactRandomReduction
import Paper7.CircuitLanguageShortWitness

/-! Standardize the number of fair bits to one monomial in the original
input length. The paid ordinary prefix transducer consumes exactly the
GB6 randomness; each true draw has the same number of padded preimages. -/
namespace Paper7.GlobalParityRandomPadding
open GlobalParityBareModulusData GlobalParityModulusMenu GlobalParityExactRandomReduction GlobalParityModulusCoins
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open scoped Classical

def A (c:ℕ) := 16*(c+1)^2
def powSize (c e:ℕ) (x:Input) := A c*(x.1+1)^(e*2)

theorem fits (c e:ℕ) (x:Input) : totalCoins c e x≤powSize c e x := by
  let v:=(x.1+1)^e;let a:=amount c e x+1
  have z:0<v:=pow_pos (Nat.succ_pos _) e
  have lt:a≤(c+1)*v := by change c*v+1≤(c+1)*v;rw [Nat.add_mul,Nat.one_mul];omega
  have pos:0<a:=Nat.succ_pos _
  have sq:=Nat.mul_self_le_mul_self lt
  have top:=GlobalParityModulusCoins.bound (amount c e x)
  change totalCoins c e x≤8*a*a+8*a at top
  change _≤16*(c+1)^2*(x.1+1)^(e*2);rw [pow_mul];change _≤16*(c+1)^2*v^2
  exact top.trans (by nlinarith [Nat.mul_le_mul_left a pos,sq])

def split (a b:ℕ) (h:a≤b) : (Fin b→Bool) ≃ ((Fin a→Bool)×(Fin (b-a)→Bool)) :=
  (Equiv.arrowCongr (finCongr (show b=a+(b-a) by omega)) (Equiv.refl Bool)).trans (cut a (b-a))

theorem split_spells {a b:ℕ} (h:a≤b) (f:Fin b→Bool) :
    List.ofFn f=List.ofFn ((split a b h f).1)++List.ofFn ((split a b h f).2) := by
  have eq:b=a+(b-a):=by omega
  apply (List.ofFn_congr eq f).trans
  exact List.ofFn_add

structure Pad (c e:ℕ) where
  x:Input
  raw:Fin (powSize c e x)→Bool

def view (t:Pad c e) : Tape c e :=
  ⟨t.x, (split (totalCoins c e t.x) (powSize c e t.x) (fits c e t.x) t.raw).1⟩

def rawWord (t:Pad c e) := List.ofFn t.raw
def file (t:Pad c e) := NativeDfsControl.Files.pair (Fields.bits t.x) (rawWord t)

theorem file_pair (t:Pad c e) : Fields.word (file t)=ReductionLanguages.pair t.x t.raw := by
  rw [←Fields.word_bits (ReductionLanguages.pair t.x t.raw),ShortWitness.original_pair];rfl

theorem shortened (c e:ℕ) : Exec (@file c e) (fun t=>bare (view t)) := by
  let s:=@file c e;let leftover:=fun t:Pad c e=>List.ofFn ((split _ _ (fits c e t.x) t.raw).2)
  have first:Prints s (fun t=>Fields.bits t.x):=fst_ _ _
  have time : Exec s (fun t=>tally (totalCoins c e t.x)) := by
    obtain ⟨D,o,K,f,computed⟩:=coin_file c e
    apply PermissionFixedPhysicalMap.compose (printed first)
    refine ⟨D,o,K,f,?_⟩;intro t;change Decoder.At D o (Fields.word (Fields.bits t.x)) _ (K*((Fields.word (Fields.bits t.x)).1+1)^f);rw [Fields.word_bits];exact computed t.x
  have bytes_:Prints s (fun t=>bytes (view t)++leftover t):=
    (snd_ (fun t:Pad c e=>Fields.bits t.x) rawWord).congr (fun t=>split_spells (fits c e t.x) t.raw)
  have paired:=GlobalParityModulusMenu.both time (printed bytes_)
  have actual:=splitAt_ (fun t:Pad c e=>bytes (view t)) leftover (fun t=>tally (totalCoins c e t.x))
    (fun t=>by simp only [tally,List.length_replicate,bytes,List.length_ofFn];rfl)
  exact GlobalParityModulusMenu.both (printed first) (PermissionFixedPhysicalMap.compose paired (printed actual.first))

theorem multiplicity {a b:ℕ} (h:a≤b) (p:(Fin a→Bool)→Prop) [DecidablePred p] :
    Fintype.card {f:Fin b→Bool//p ((split a b h f).1)}=Fintype.card {r:Fin a→Bool//p r}*2^(b-a) := by
  classical
  let E:=split a b h
  let first : {f:Fin b→Bool//p (E f).1} ≃ {g:(Fin a→Bool)×(Fin (b-a)→Bool)//p g.1} :=
    Equiv.subtypeEquiv E (fun _=>Iff.rfl)
  let last_ : {g:(Fin a→Bool)×(Fin (b-a)→Bool)//p g.1} ≃ ({r:Fin a→Bool//p r} × (Fin (b-a)→Bool)) :=
    ⟨fun g=>(⟨g.val.1,g.property⟩,g.val.2),fun g=>⟨(g.1.val,g.2),g.1.property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [Fintype.card_congr (first.trans last_),Fintype.card_prod];simp

#print axioms shortened
#print axioms multiplicity
end Paper7.GlobalParityRandomPadding
