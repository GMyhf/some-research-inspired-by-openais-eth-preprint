import Paper7.CircuitLanguageExactWidthSharpShiftPrinter
import Paper7.CircuitLanguageExactWidthSharpShiftCosts
import Paper7.CircuitLanguageExactWidthUnlist

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
open Relativized Counter ReductionLanguages WordSimulation.MultiTape CircuitEncoding OrdinaryFile

def bare (x : Code.Packed):=Code.write x.2
def before (x : Code.Packed):=ExplicitFile.word x.2
def used (x : Code.Packed):=(named x.2).length
def after (x : Code.Packed):=ExplicitFile.word (compressed x.2)
def volume (x : Code.Packed):=(bare x).length+x.1+1
def trials (x : Code.Packed):=2^(used x)
noncomputable def models (x : Code.Packed):=acceptingCount (compressed x.2)
noncomputable def countField (x : Code.Packed):=Fields.natField (models x)
noncomputable def marked (x : Code.Packed):=Tagged.pairWord (countField x) (after x)
noncomputable def joined (x : Code.Packed):=Tagged.pairWord (marked x) (before x)
noncomputable def fullCount (x : Code.Packed):=Code.field (x.1+1) (acceptingCount x.2)

theorem positive (x : Code.Packed):0<trials x:=Nat.two_pow_pos _
theorem used_le (x : Code.Packed):used x≤x.1:=by
  have s:=List.Nodup.length_le_card (CompactWords.nodup (embed x.2));simpa only [Fintype.card_fin] using s
theorem count_le (x : Code.Packed):models x≤2^(used x):=by
  have h:=List.count_le_length (a:=true) (l:=votes (compressed x.2))
  rw [vote_count,vote_length] at h;exact h

theorem bare_small:Small volume (fun x=>(bare x).length):=(Small.identity volume).dominated (by intro x;unfold volume;omega)
theorem before_size (x : Code.Packed):(before x).length=volume x:=by simp [before,volume,bare,ExplicitFile.word,Fields.unary];omega
theorem before_small:Small volume (fun x=>(before x).length):=(Small.identity volume).dominated (fun x=>(before_size x).le)
set_option maxHeartbeats 2000000 in
theorem after_small:Small volume (fun x=>(after x).length):=by
  obtain ⟨K,d,B⟩:=normalized
  refine ⟨fun n=>K*(n+1)^d,(PolyBound.constant K).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow d),?_⟩
  intro x
  have size_:(OrdinaryFile.listed x.2).1≤K*((Fields.word (Code.write x.2)).1+1)^d:=(B x.2).2
  change (OrdinaryFile.listed x.2).1≤K*(volume x+1)^d
  apply size_.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  change (bare x).length+1≤volume x+1;unfold volume;omega
theorem natfield_small:Small volume (fun x=>(countField x).length):=by
  let cap:=((Small.constant volume 2).mul ((Small.identity volume).add (Small.constant volume 1))).add (Small.constant volume 1)
  apply cap.dominated;intro x;change (Fields.natField (models x)).length≤2*(volume x+1)+1
  rw [Fields.field_size]
  have h:=digit_bound _ _ (count_le x)
  have k:=used_le x;unfold volume;omega
theorem marked_small:Small volume (fun x=>(marked x).length):=pair_small natfield_small after_small
theorem joined_small:Small volume (fun x=>(joined x).length):=pair_small marked_small before_small

theorem input_route:Routed volume trials bare before:=by
  let fee:=fun x=>100*(volume x+1)^2
  apply Routed.basic positive Listings.machine Listings.out fee ((Small.identity volume).tariff 100 2)
  intro x;exact Listings.listed x.2

theorem compact_route:Routed volume trials before after:=by
  have strip:Routed volume trials before bare:=by
    apply Routed.basic positive ListedHeader.strip ListedHeader.stripped (fun x=>3*(before x).length+5)
      (((Small.constant volume 3).mul before_small).add (Small.constant volume 5))
    intro x;exact ListedHeader.tail_file x.1 (bare x)
  obtain ⟨K,d,B⟩:=normalized
  have compact:Routed volume trials bare after:=by
    apply Routed.basic positive normalize result _ (bare_small.tariff K d)
    intro x;exact (B x.2).1
  exact Routed.thenDo positive strip compact

theorem counter_route:Routed volume trials after countField:=by
  obtain ⟨D,o,K,d,run_⟩:=listed_count
  exact ⟨D,o,_,after_small.tariff K d,fun x=>run_ (compressed x.2)⟩

theorem tally_route:Routed volume trials bare joined:=by
  have counting:Routed volume trials after marked:=Routed.packed positive counter_route after_small natfield_small
  have shorter:=Routed.thenDo positive compact_route counting
  exact Routed.thenDo positive input_route (Routed.packed positive shorter before_small marked_small)

theorem restore_route:Routed volume trials joined fullCount:=by
  obtain ⟨D,o,K,d,M⟩:=printed
  apply Routed.basic positive D o _ (joined_small.tariff K d)
  intro x
  have v:=M x.1 (used x) (models x) (Code.write (compressed x.2)) (bare x) (used_le x) (count_le x)
  change Decoder.At D o (Fields.word (joined x)) (Fields.word (Code.field (x.1+1) (models x*2^(x.1-used x)))) _ at v
  have eq:acceptingCount x.2=models x*2^(x.1-used x):=multiplicity x.2
  unfold fullCount;rw [eq];exact v

theorem original:∃M : Decider,∃out : Fin M.k,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),
    let S:=(Code.write c).length;let u:=(named c).length
    Decoder.At M out (Fields.word (Code.write c)) (Fields.word (Code.field (w+1) (acceptingCount c))) (2^u*(K*(S+w+2)^d)):=by
  obtain ⟨D,o,K,d,run_⟩:=Routed.bound (Routed.thenDo positive tally_route restore_route)
  refine ⟨D,o,K,d,?_⟩;intro w c;exact run_ ⟨w,c⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.original

