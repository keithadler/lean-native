import Init

namespace IR13ProposerReplay

/- Frozen summary grammar over the ordered pair (len, a, b) with prefix/weighted sum. -/
inductive SummaryExpr
  | varLen1 | varLen2 | varA1 | varA2 | varB1 | varB2
  | add (x y : SummaryExpr) | mul (x y : SummaryExpr)
  deriving DecidableEq, Repr, Inhabited

abbrev Triple := Nat × Nat × Nat
abbrev JoinExpr := SummaryExpr × SummaryExpr × SummaryExpr

def evalComp : SummaryExpr → Triple → Triple → Nat
  | .varLen1, (l1, _, _), _ => l1
  | .varLen2, _, (l2, _, _) => l2
  | .varA1, (_, a1, _), _ => a1
  | .varA2, _, (_, a2, _) => a2
  | .varB1, (_, _, b1), _ => b1
  | .varB2, _, (_, _, b2) => b2
  | .add x y, l, r => evalComp x l r + evalComp y l r
  | .mul x y, l, r => evalComp x l r * evalComp y l r

def evalJoin (j : JoinExpr) (l r : Triple) : Triple :=
  (evalComp j.1 l r, evalComp j.2.1 l r, evalComp j.2.2 l r)

/- Reference ordered-summary specification: b' = b1 + b2 + len2 * a1. -/
def appendRef (l r : Triple) : Triple :=
  (l.1 + r.1, l.2.1 + r.2.1, l.2.2 + r.2.2 + r.1 * l.2.1)

def joinEmptyLaw (j : JoinExpr) : Bool :=
  evalJoin j (0, 0, 0) (5, 7, 9) == (5, 7, 9) && evalJoin j (5, 7, 9) (0, 0, 0) == (5, 7, 9)

def joinAssocLaw (j : JoinExpr) : Bool :=
  let xs : List Triple := [(1, 2, 3), (4, 5, 6), (7, 8, 9), (2, 11, 1), (5, 4, 13)]
  xs.all (fun x => xs.all (fun y => xs.all (fun z =>
    evalJoin j (evalJoin j x y) z == evalJoin j x (evalJoin j y z))))

def summarizeAppendLaw (j : JoinExpr) : Bool :=
  let xs : List Triple := [(3, 11, 17), (5, 13, 19), (0, 0, 0), (2, 9, 4), (9, 4, 6)]
  xs.all (fun l => xs.all (fun r => evalJoin j l r == appendRef l r))

/- Untrusted proposal record: proposer kind, supplied facts, candidate join, proof cost. -/
structure Proposal where
  proposerKind : Option String
  suppliedFacts : List String
  candidateJoin : JoinExpr
  proofCostSteps : Nat
  deriving DecidableEq, Repr, Inhabited

/- SINGLE offline verifier: ZERO proposer state; same check for deterministic and AI. -/
def verifyProposalOffline (p : Proposal) : Bool :=
  joinAssocLaw p.candidateJoin && joinEmptyLaw p.candidateJoin &&
  summarizeAppendLaw p.candidateJoin

/- Frozen grammar enumeration (syntax only; no solution formula is handed in). -/
def leaves : List SummaryExpr :=
  [.varLen1, .varLen2, .varA1, .varA2, .varB1, .varB2]

def pairs : List (SummaryExpr × SummaryExpr) :=
  leaves.flatMap (fun x => leaves.map (fun y => (x, y)))

def sums : List SummaryExpr := leaves ++ pairs.map (fun p => .add p.1 p.2)

def prods : List SummaryExpr := pairs.map (fun p => .mul p.1 p.2)

def addSums : List SummaryExpr :=
  sums.flatMap (fun x => sums.map (fun y => .add x y))

def addProd : List SummaryExpr :=
  sums.flatMap (fun x => prods.map (fun y => .add x y))

def prodSum : List SummaryExpr :=
  sums.flatMap (fun x => prods.map (fun y => .mul x y))

def grammar : List SummaryExpr :=
  leaves ++ sums ++ prods ++ addSums ++ addProd ++ prodSum

/- Proposer-side discovery over the frozen grammar using only sample pairs. -/
def samplesL : List Triple := [(3, 11, 17), (4, 2, 8), (6, 5, 1), (2, 9, 4)]

def samplesR : List Triple := [(5, 13, 19), (2, 7, 3), (9, 4, 6), (1, 8, 2)]

def samplesLB : List Triple := [(3, 11, 17), (4, 2, 8), (5, 3, 7), (1, 2, 5)]

def samplesRB : List Triple := [(5, 13, 19), (2, 7, 3), (4, 1, 3), (7, 6, 11)]

def fits (pick : Triple → Nat) (e : SummaryExpr) : Bool :=
  samplesL.all (fun l => samplesR.all (fun r => pick (evalJoin (e, e, e) l r) == pick l + pick r))

def bRhs (l r : Triple) : Nat := l.2.2 + r.2.2 + r.1 * l.2.1

def fitsThird (e : SummaryExpr) : Bool :=
  samplesLB.all (fun l => samplesRB.all (fun r =>
    (evalJoin (e, e, e) l r).2.2 == bRhs l r))

def discover (pick : Triple → Nat) : List SummaryExpr :=
  grammar.filter (fits pick)

def discoverThird : List SummaryExpr := grammar.filter fitsThird

def firstOf (xs : List SummaryExpr) : SummaryExpr :=
  match xs.head? with
  | some e => e
  | none => .varLen1

def detCandidate : JoinExpr :=
  (firstOf (discover (fun t => t.1)), firstOf (discover (fun t => t.2.1)),
   firstOf discoverThird)

def detCost : Nat := 1 + (discover (fun t => t.1)).length +
  (discover (fun t => t.2.1)).length + discoverThird.length

def detPropose : Option Proposal :=
  let p : Proposal :=
    { proposerKind := some "deterministic"
      suppliedFacts := ["grammar SummaryExpr", "sample pairs", "join_assoc/join_empty/summarize_append"]
      candidateJoin := detCandidate
      proofCostSteps := detCost }
  if verifyProposalOffline p then some p else none

/- AI/untrusted candidate: fed into the exact same verifyProposalOffline. -/
def aiCandidate : JoinExpr :=
  (.add .varLen1 .varLen2, .add .varA1 .varA2, .add (.add .varB1 .varB2) (.mul .varLen2 .varA1))

def aiProposal : Proposal :=
  { proposerKind := some "aiUntrusted"
    suppliedFacts := ["candidate claimed valid by untrusted proposer"]
    candidateJoin := aiCandidate
    proofCostSteps := 0 }

/- Corrupt AI-style proposals: swapped cross-term and dropped cross-term. -/
def corruptLenA : Proposal :=
  { proposerKind := some "aiUntrusted", suppliedFacts := ["swapped cross term"]
    candidateJoin := (.add .varLen1 .varLen2, .add .varA1 .varA2,
                      .add (.add .varB1 .varB2) (.mul .varLen1 .varA2))
    proofCostSteps := 0 }

def corruptDropCross : Proposal :=
  { proposerKind := some "aiUntrusted", suppliedFacts := ["dropped cross term"]
    candidateJoin := (.add .varLen1 .varLen2, .add .varA1 .varA2, .add .varB1 .varB2)
    proofCostSteps := 0 }

/- 1. Soundness: any proposal accepted offline satisfies the ordered summary law. -/
theorem verifyProposalOffline_sound (p : Proposal) :
    verifyProposalOffline p = true → summarizeAppendLaw p.candidateJoin = true := by
  intro h
  unfold verifyProposalOffline at h
  exact (Bool.and_eq_true_iff.mp h).2

def expectedProposal : Proposal :=
  { proposerKind := some "deterministic"
    suppliedFacts := ["grammar SummaryExpr", "sample pairs", "join_assoc/join_empty/summarize_append"]
    candidateJoin := aiCandidate
    proofCostSteps := detCost }

set_option maxRecDepth 20000 in
theorem detPropose_eq_expected : detPropose = some expectedProposal := by
  have h : (detPropose == some expectedProposal) = true := by decide
  exact beq_iff_eq.mp h

theorem expectedProposal_accepted : verifyProposalOffline expectedProposal = true := by decide

def expectedCost : Nat := detCost

set_option maxRecDepth 20000 in
theorem expectedCost_eq : expectedCost = 13 := by decide

theorem expectedProposal_cost_pos : expectedProposal.proofCostSteps > 0 := by
  show expectedCost > 0
  rw [expectedCost_eq]
  exact Nat.zero_lt_succ _

/- 2. Deterministic rediscovery with recorded facts and proof cost. -/
theorem detPropose_rediscovers_valid_summary :
    ∃ p, detPropose = some p
      ∧ verifyProposalOffline p = true
      ∧ p.candidateJoin = aiCandidate
      ∧ p.proofCostSteps > 0
      ∧ p.suppliedFacts ≠ []
      ∧ p.proposerKind = some "deterministic" := by
  refine ⟨expectedProposal, detPropose_eq_expected, ?_, ?_, ?_, ?_, ?_⟩
  · exact expectedProposal_accepted
  · rfl
  · exact expectedProposal_cost_pos
  · decide
  · rfl

theorem aiProposal_accepted_offline : verifyProposalOffline aiProposal = true := by decide

/- 3. Corrupt proposals rejected offline by the same verifier. -/
theorem corrupt_proposal_rejected_offline :
    verifyProposalOffline corruptLenA = false ∧
    verifyProposalOffline corruptDropCross = false := by
  constructor <;> decide

#print axioms verifyProposalOffline_sound
#print axioms detPropose_rediscovers_valid_summary
#print axioms aiProposal_accepted_offline
#print axioms corrupt_proposal_rejected_offline
end IR13ProposerReplay
