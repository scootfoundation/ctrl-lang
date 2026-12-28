# Web pages

[Home](index.html)

A program can run on a web page. It shows a page, waits for something to happen, and shows the next one. Build it into a folder of files that any web server can serve:

```
./ctrl --web examples/counter out
python3 -m http.server --directory out
```

This needs Node as well as clang. The browser needs JSPI, which recent versions of the major browsers have.

## A counter

```typescript
shell module main exports { main };

import { Page, show, next, Clicked, Changed, Received } from module browser;
import { Html, Text, Element, Attr, OnClick } from module html;

main: () => void uses Page
main = () => { loop(0); };

loop: (integer) => void uses Page
loop = (count) => {
  show(view(count));
  changed = match next() {
    Clicked(name) then step(count, name)
    Changed(name, text) then count
    Received(tag, reply) then count
  };
  return loop(changed);
};

step: (integer, string) => integer
step = (count, name) => {
  if (name == "add") { return count + 1; }
  return 0;
};

view: (integer) => Html
view = (count) => Element("div", [], [
  Element("p", [], [Text("Clicked " + toString(count) + " times")]),
  Element("button", [OnClick("add")], [Text("Add one")]),
  Element("button", [OnClick("reset")], [Text("Reset")])
]);
```

## A larger one

[Book search](books/) is published with these pages. It searches a JSON file of books and keeps a reading list in the browser. [Its source](https://github.com/scootfoundation/ctrl-lang/tree/main/examples/books) keeps the decisions in pure modules, so a test drives the whole app with events of its own, including a reply that arrives late. Files in a program's `static/` folder are copied into what is built.

## The html module

`import { Html, Text, Element, Attr, OnClick, OnInput, render } from module html;`

A page is plain data: `Text(words)`, or `Element(tag, attributes, children)`. An attribute is `Attr(name, value)`, `OnClick(name)` or `OnInput(name)`. Words and values are escaped. Tag and attribute names are not, so do not build them from what someone typed. `render` gives the HTML text.

## The browser module

`import { Page, Event, Clicked, Changed, Received, show, next } from module browser;` in a `shell` module.

| Name | What it does |
| --- | --- |
| `show(page)` | Puts the page on screen. Elements that stay are kept, so typing is not interrupted. |
| `next()` | Waits, then gives `Clicked(name)`, `Changed(name, text)` for typing, or `Received(tag, reply)` |
| `Page.fetch(tag, url)` | Starts a request. The reply arrives later through `next`, with `None` if it failed. |
| `Page.keep(name, text)` | Keeps text in the browser |
| `Page.kept(name)` | What was kept, or `None` |

Every operation is in the `Page` effect, so a test can handle it and drive the program with events of its own. `html` and `browser` are built in, so your own modules cannot have those names.
