import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.BackdoorPhysicalLeafDimensionPrinter
import Paper7.BackdoorCountStream

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry
open RankReduction RankReduction.Physical CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeDfsControl

theorem input_sizes (L:BackdoorCount.Input n r) (B z:Support n):
    let s:=(occurrences L).length;let M:=n+r+s+1
    (source L B z).1+1≤128*M^2 ∧ (measuredFile L B z).1+1≤128*M^2:=by
  let s:=(occurrences L).length;let M:=n+r+s+1;let w:=(contents L B z).length;let d:=Bᶜ.card
  have ww:w=n+n+s*r+s*n:=word_length ..
  have nr:n≤M:=by dsimp only [M];omega
  have rr:r≤M:=by dsimp only [M];omega
  have ss:s≤M:=by dsimp only [M];omega
  have dp:d≤n:=by simpa only [d,Fintype.card_fin] using Finset.card_le_univ Bᶜ
  have pos:1≤M:=by dsimp only [M];omega
  have sq:M≤M*M:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left M pos
  have a:=Nat.mul_le_mul ss rr;have b:=Nat.mul_le_mul ss nr
  have hdr3:(RawFamily.header (![n,r,s]:Fin 3→ℕ) 3 le_rfl).length=n+r+s:=by
    simp only [RawFamily.header,List.length_append,List.length_replicate,List.length_nil,Nat.zero_add];rfl
  have hdr4:(RawFamily.header (Explicit.Original.values n r s d) 4 le_rfl).length=n+r+s+d:=by
    simp only [RawFamily.header,List.length_append,List.length_replicate,List.length_nil,Nat.zero_add];rfl
  change (RawFamily.file (![n,r,s]:Fin 3→ℕ) (contents L B z)).length*8+1≤128*M^2 ∧ (RawFamily.file (Explicit.Original.values n r s d) (contents L B z)).length*8+1≤128*M^2
  simp only [RawFamily.file,List.length_append,List.length_map,List.length_cons,List.length_nil,hdr3,hdr4,pow_two]
  change (n+r+s+w+1)*8+1≤_ ∧ (n+r+s+d+w+1)*8+1≤_;omega

def digits (L:BackdoorCount.Input n r) (B z:Support n):=
  BitStream.low ((Relay.residual (leaf L B z)).1+1) (fiber L B z).card []

theorem sparse_leaf:∃P:ReductionLanguages.Decider,∃o:Fin P.k,∃C e:ℕ,∀{n r:ℕ} (L:BackdoorCount.Input n r) (B z:Support n),
    z⊆B→Low L B→let M:=n+r+(occurrences L).length+1;let W:=C*M^e
    ∃t,t≤2^Relay.degreeRank (leaf L B z)*W ∧ FileCall.Returns P o (source L B z) (Fields.word (digits L B z)) t W:=by
  obtain ⟨P,i,f,A,ea,u,measured⟩:=measure_printer
  obtain ⟨Q,j,g,H,eh,v,coeffs⟩:=dense_printer
  obtain ⟨K,h,B0,eb,count_⟩:=LeafPorts.dense_count
  let P':=call P i Q;let i':=Preparation.slot i j
  let fee:=fun m:ℕ=>A*(128*(m+1)^2)^ea+H*(128*(m+1)^2)^eh+B0*(m+1)^eb+3
  have pol:ReductionLanguages.PolyBound fee:=by
    dsimp only [fee];repeat' first|exact ReductionLanguages.PolyBound.identity|apply ReductionLanguages.PolyBound.constant|apply ReductionLanguages.PolyBound.add|apply ReductionLanguages.PolyBound.mul|apply ReductionLanguages.PolyBound.pow
  obtain ⟨C,e,price⟩:=pol
  refine ⟨call P' i' K,Preparation.slot i' h,C,e,?_⟩
  intro n r L B z hz low
  let s:=(occurrences L).length;let N:=n+r+s;let W:=C*(N+1)^e;let rank_:=Relay.degreeRank (leaf L B z)
  let q:=compactRows L B z;let x:=source L B z;let y:=measuredFile L B z;let file:=LeafFile.dense q;let out:=Fields.word (digits L B z)
  have eq:q.length=r:=List.length_ofFn
  have cap:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  have sz:=input_sizes L B z
  obtain ⟨t,bt,r1,at1,file1⟩:=u x;rw [measured] at file1
  obtain ⟨p,bp,r2,at2,file2⟩:=v y;rw [coeffs L B z hz low] at file2
  have e1:=FileCall.from_clock P i x y t ⟨r1,at1,file1⟩
  have e2:=FileCall.from_clock Q j y file p ⟨r2,at2,file2⟩
  obtain ⟨p',tp,rn⟩:=FileCall.executed P i Q j x y file t p t p e1 e2
  obtain ⟨u',bu,rn'⟩:=count_ q
  have value:(zeroSet q).card=(fiber L B z).card:=by simpa only [Fintype.card_coe] using Fintype.card_congr (branchEquiv L B z hz low)
  have digits_:LeafFile.outputDigits q=digits L B z:=by unfold LeafFile.outputDigits digits;rw [value];rfl
  rw [digits_] at rn'
  let base:=B0*(Bᶜ.card+q.length+1)^eb
  obtain ⟨t',total,result_⟩:=FileCall.executed P' i' K h x file out p' u' (max t p) base rn rn'
  have c1:=bt.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left sz.1 ea));have c2:=bp.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left sz.2 eh))
  have bn:Bᶜ.card+q.length+1≤N+1:=by rw [eq];dsimp only [N];omega
  have c3:base≤B0*(N+1)^eb:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bn eb)
  change t≤A*(128*(N+1)^2)^ea at c1;change p≤H*(128*(N+1)^2)^eh at c2
  have bill:t+p+base+2≤W:=by apply le_trans _ (price N);change _≤A*(128*(N+1)^2)^ea+H*(128*(N+1)^2)^eh+B0*(N+1)^eb+3;omega
  have shift:=Nat.le_mul_of_pos_left (t+p+2) (pow_pos (by decide:0<2) rank_)
  change u'≤2^rank_*base at bu
  have top:t'≤2^rank_*(base+(t+p+2)):=by rw [Nat.mul_add];omega
  refine ⟨t',top.trans (Nat.mul_le_mul_left _ (by omega : base+(t+p+2)≤W)),result_.1,result_.2.1,result_.2.2.1,?_⟩
  intro c hc i;have bound:=result_.2.2.2 c hc i;have larger:((max (max t p) base:ℕ):ℤ)≤(W:ℤ):=by exact_mod_cast (by omega : max (max t p) base≤W)
  exact ⟨(neg_le_neg larger).trans bound.1,bound.2.trans larger⟩

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.sparse_leaf

