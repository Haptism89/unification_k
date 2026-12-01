# Proof candidates

The results below follow immediately from the main theorem and from standard facts. They are
**proof candidates**: they are not formalized in Lean and have not been refereed. The Lean files
prove only what the README says.

Throughout, a unifier of a formula φ is a substitution σ with σ(φ) ∈ **K**, and md(ψ) is the
modal depth of ψ. We use two standard facts.

- **K** is decidable (see P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, Cambridge
  University Press 2001, Chapter 6).
- **K** is closed under substitution.

**Fact (ground unifiers).** If φ is unifiable, then it has a ground unifier, and it has one whose
formulas have modal depth at most that of a given unifier.

*Proof.* Let σ be a unifier and let τ send every variable to ⊤. Since **K** is closed under
substitution, τ(σ(φ)) ∈ **K**. So τ∘σ is a unifier, its values τ(σ(p)) are ground, and
md(τ(σ(p))) = md(σ(p)). ∎

## Candidate 1. Unification in K is Σ⁰₁-complete, already for formulas in one variable.

*Proof.* *Membership in Σ⁰₁.* By the fact above, φ is unifiable iff some substitution of ground
formulas for the variables of φ turns it into a theorem of **K**. These substitutions can be
enumerated and **K** is decidable, so the unifiable formulas form a Σ⁰₁ set.

*Hardness.* Post's proof of the theorem of Markov and Post reduces the halting problem of a Turing
machine to the word problem of a finite presentation by a computable map. Applied to a machine
with Σ⁰₁-complete halting problem, it gives a presentation whose word problem is Σ⁰₁-complete.
By Proposition 3.12 of the note, u ≈ v iff Φ_{u,v} is unifiable, and (u, v) ↦ Φ_{u,v} is
computable, with Φ_{u,v} in the single variable p. So this word problem many-one reduces to the
unification of one-variable formulas. ∎

The Lean files prove the reduction and its computability (`prop_3_12`, `computable_gnum_phiFin`),
but not membership in Σ⁰₁ or the Σ⁰₁-completeness of the word problem.

## Candidate 2. Admissibility in K is undecidable. It is Π⁰₁-complete, already for rules φ/⊥ with φ in one variable.

A rule φ/ψ is admissible in **K** iff σ(φ) ∈ **K** implies σ(ψ) ∈ **K** for every substitution σ.

*Proof.* Since σ(⊥) = ⊥ and ⊥ ∉ **K**, the rule φ/⊥ is admissible iff no substitution turns φ
into a theorem, that is, iff φ is not unifiable. So by Candidate 1 the admissible rules of this
form are the complement of a Σ⁰₁-complete set, hence Π⁰₁-hard. Membership in Π⁰₁ holds for every
rule φ/ψ. Admissibility says that for all substitutions of the finitely many variables of φ and ψ,
a decidable condition holds, since **K** is decidable. ∎

The equivalence "φ/⊥ is admissible iff φ is not unifiable" is proved in Lean for the formulas of
the second and third proofs (`reduction_admissibility` in `KCounter`, `passive_reduction` in
`KMargins`).

## Candidate 3. There is no computable bound on the modal depth of unifiers, already for formulas in one variable.

More precisely, there is no computable function f such that every unifiable formula φ in one variable
has a unifier σ with md(σ(p)) ≤ f(φ).

*Proof.* Suppose there were such an f. By the fact above, φ is then unifiable iff it has a ground
unifier σ with md(σ(p)) ≤ f(φ). Up to equivalence in **K** there are only finitely many ground
formulas of modal depth at most d, and a list of representatives can be computed from d. Indeed
for d = 0 the formulas ⊤ and ⊥ suffice, and the ground formulas of depth at most d + 1 are, up to
equivalence, the Boolean combinations of the formulas □ψ with ψ in the list for d. Replacing σ(p)
by an equivalent formula does not change whether σ(φ) ∈ **K**. So we could decide whether φ is
unifiable by testing finitely many formulas with the decision procedure for **K**. This
contradicts the main theorem. ∎

The same argument shows that there is no computable bound on the length of unifiers.
